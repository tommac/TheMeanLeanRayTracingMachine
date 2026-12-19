/-
  TheMeanLeanRayTracingMachine.ImageIO
  100% Pure-Lean Image Output Pipeline:
  1. Standard RFC 2083 / ISO 15948 PNG encoder (IEEE 802.3 CRC-32, RFC 1950 zlib,
     RFC 1951 DEFLATE blocks, Adler-32 checksum — zero external C/FFI libraries!)
  2. Binary Netpbm PPM (P6) encoder
  3. 24-bit ANSI TrueColor Unicode Half-Block (`▀`) box-supersampled terminal display
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math

namespace TheMeanLeanRayTracingMachine

open FastArray

/-! ## Pure-Lean IEEE 802.3 CRC-32 & RFC 1950 Adler-32 -/

private def buildCrc32Table : Array UInt32 := Id.run do
  let mut tbl : Array UInt32 := Array.mkEmpty 256
  for i in [0:256] do
    let mut c : UInt32 := UInt32.ofNat i
    for _ in [0:8] do
      if (c &&& 1) != 0 then
        c := (0xEDB88320 : UInt32) ^^^ (c >>> 1)
      else
        c := c >>> 1
    tbl := tbl.push c
  return tbl

private def crc32Table : Array UInt32 := buildCrc32Table

def crc32Update (crcInit : UInt32) (data : ByteArray) (start stop : Nat) : UInt32 := Id.run do
  let mut c := crcInit
  let tbl := crc32Table
  let endIdx := Nat.min stop data.size
  for i in [start:endIdx] do
    let b := bget data (USize.ofNat i)
    let idx := ((c ^^^ b.toUInt32) &&& 0xFF).toUSize
    c := u32get tbl idx ^^^ (c >>> 8)
  return c

def crc32Chunk (chunkType : ByteArray) (chunkData : ByteArray) : UInt32 :=
  let c1 := crc32Update 0xFFFFFFFF chunkType 0 chunkType.size
  let c2 := crc32Update c1 chunkData 0 chunkData.size
  c2 ^^^ 0xFFFFFFFF

/-- RFC 1950 Adler-32 checksum with batched modulo `65521` (zero UInt32 overflow!). -/
def adler32 (data : ByteArray) : UInt32 := Id.run do
  let modBase : UInt32 := 65521
  let mut s1 : UInt32 := 1
  let mut s2 : UInt32 := 0
  let n := data.size
  let mut pos : Nat := 0
  while pos < n do
    let chunkEnd := Nat.min n (pos + 5552)
    for i in [pos:chunkEnd] do
      let b := (bget data (USize.ofNat i)).toUInt32
      s1 := s1 + b
      s2 := s2 + s1
    s1 := s1 % modBase
    s2 := s2 % modBase
    pos := chunkEnd
  return (s2 <<< 16) ||| s1

/-! ## Pure-Lean RFC 2083 PNG Encoder -/

@[always_inline] private def pushU32BE (buf : ByteArray) (v : UInt32) : ByteArray :=
  let buf := buf.push ((v >>> 24) &&& 0xFF).toUInt8
  let buf := buf.push ((v >>> 16) &&& 0xFF).toUInt8
  let buf := buf.push ((v >>> 8)  &&& 0xFF).toUInt8
  buf.push (v &&& 0xFF).toUInt8

@[always_inline] private def pushU16LE (buf : ByteArray) (v : UInt16) : ByteArray :=
  let buf := buf.push (v &&& 0xFF).toUInt8
  buf.push ((v >>> 8) &&& 0xFF).toUInt8

private def appendPngChunk (out : ByteArray) (tagAscii : String) (payload : ByteArray) : ByteArray :=
  let tagBytes := tagAscii.toUTF8
  let crc := crc32Chunk tagBytes payload
  let out := pushU32BE out (UInt32.ofNat payload.size)
  let out := out ++ tagBytes
  let out := out ++ payload
  pushU32BE out crc

/-- Encode 8-bit RGB `rgbBytes` (`width * height * 3`) into a standard `.png` `ByteArray`. -/
def encodePNG (width height : Nat) (rgbBytes : ByteArray) : ByteArray := Id.run do
  -- 1. Build PNG scanlines (1 filter byte `0x00` per row + `width * 3` RGB bytes)
  let rowStride := width * 3
  let rawSize := height * (1 + rowStride)
  let mut rawScanlines := ByteArray.emptyWithCapacity rawSize
  for y in [0:height] do
    rawScanlines := rawScanlines.push 0 -- Filter type 0 (None)
    let rowStart := y * rowStride
    rawScanlines := ByteArray.copySlice rgbBytes rowStart rawScanlines rawScanlines.size rowStride false

  -- 2. Wrap `rawScanlines` in RFC 1950 zlib stream with RFC 1951 DEFLATE blocks (up to 65535 B/block)
  let maxBlock : Nat := 65535
  let numBlocks := if rawScanlines.isEmpty then 1 else (rawScanlines.size + maxBlock - 1) / maxBlock
  let mut zlibStream := ByteArray.emptyWithCapacity (rawScanlines.size + numBlocks * 5 + 16)
  -- Zlib header: CMF = 0x78 (DEFLATE, 32K window), FLG = 0x01 (FCHECK: 0x7801 % 31 == 0)
  zlibStream := zlibStream.push 0x78
  zlibStream := zlibStream.push 0x01

  if rawScanlines.isEmpty then
    zlibStream := zlibStream.push 0x01 -- BFINAL=1, BTYPE=00
    zlibStream := pushU16LE zlibStream 0
    zlibStream := pushU16LE zlibStream 0xFFFF
  else
    let mut offset : Nat := 0
    while offset < rawScanlines.size do
      let rem := rawScanlines.size - offset
      let blkLen := Nat.min maxBlock rem
      let isFinal := (offset + blkLen) >= rawScanlines.size
      zlibStream := zlibStream.push (if isFinal then 0x01 else 0x00)
      let len16 : UInt16 := UInt16.ofNat blkLen
      let nlen16 : UInt16 := len16 ^^^ 0xFFFF
      zlibStream := pushU16LE zlibStream len16
      zlibStream := pushU16LE zlibStream nlen16
      zlibStream := ByteArray.copySlice rawScanlines offset zlibStream zlibStream.size blkLen false
      offset := offset + blkLen

  zlibStream := pushU32BE zlibStream (adler32 rawScanlines)

  -- 3. Assemble PNG file: Signature + IHDR + IDAT + IEND
  let mut png := ByteArray.emptyWithCapacity (zlibStream.size + 64)
  for sigByte in (#[137, 80, 78, 71, 13, 10, 26, 10] : Array UInt8) do
    png := png.push sigByte

  let mut ihdr := ByteArray.emptyWithCapacity 13
  ihdr := pushU32BE ihdr (UInt32.ofNat width)
  ihdr := pushU32BE ihdr (UInt32.ofNat height)
  ihdr := ihdr.push 8 -- bit depth 8
  ihdr := ihdr.push 2 -- color type 2 (Truecolor RGB)
  ihdr := ihdr.push 0 -- compression 0
  ihdr := ihdr.push 0 -- filter 0
  ihdr := ihdr.push 0 -- interlace 0 (none)

  png := appendPngChunk png "IHDR" ihdr
  png := appendPngChunk png "IDAT" zlibStream
  png := appendPngChunk png "IEND" ByteArray.empty
  return png

/-- Write `.png` file to disk using 100% pure Lean. -/
def writePNG (path : System.FilePath) (width height : Nat) (rgbBytes : ByteArray) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  let pngData := encodePNG width height rgbBytes
  IO.FS.writeBinFile path pngData

/-- Encode binary Netpbm `P6` `.ppm` `ByteArray`. -/
def encodePPM (width height : Nat) (rgbBytes : ByteArray) : ByteArray :=
  let header := s!"P6\n{width} {height}\n255\n".toUTF8
  header ++ rgbBytes

/-- Write `.ppm` (`P6`) file to disk using 100% pure Lean. -/
def writePPM (path : System.FilePath) (width height : Nat) (rgbBytes : ByteArray) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path (encodePPM width height rgbBytes)

/-- Save image automatically selecting `.png` or `.ppm` based on file extension. -/
def saveImage (path : System.FilePath) (width height : Nat) (rgbBytes : ByteArray) : IO Unit := do
  match path.extension with
  | some "ppm" => writePPM path width height rgbBytes
  | _          => writePNG path width height rgbBytes

/-! ## 24-Bit ANSI TrueColor Half-Block (`▀`) Terminal Renderer -/

private def sampleBoxRGB (width height : Nat) (rgb : ByteArray)
    (u0 v0 u1 v1 : Float) : UInt8 × UInt8 × UInt8 := Id.run do
  let x0 := Nat.min (width - 1) (u0 * width.toFloat).toUInt64.toNat
  let x1 := Nat.max (x0 + 1) (Nat.min width ((u1 * width.toFloat).toUInt64.toNat + 1))
  let y0 := Nat.min (height - 1) (v0 * height.toFloat).toUInt64.toNat
  let y1 := Nat.max (y0 + 1) (Nat.min height ((v1 * height.toFloat).toUInt64.toNat + 1))
  let mut sr : Nat := 0
  let mut sg : Nat := 0
  let mut sb : Nat := 0
  let mut cnt : Nat := 0
  for py in [y0:y1] do
    for px in [x0:x1] do
      let base := USize.ofNat ((py * width + px) * 3)
      sr := sr + (bget rgb base).toNat
      sg := sg + (bget rgb (base + 1)).toNat
      sb := sb + (bget rgb (base + 2)).toNat
      cnt := cnt + 1
  if cnt == 0 then
    return (0, 0, 0)
  else
    return (UInt8.ofNat (sr / cnt), UInt8.ofNat (sg / cnt), UInt8.ofNat (sb / cnt))

/-- Render an anti-aliased 24-bit ANSI TrueColor preview string using `▀` half-blocks
    (`cols` characters wide × `charRows` character lines = `cols × (2 * charRows)` pixels!). -/
def renderTerminalANSI (width height : Nat) (rgbBytes : ByteArray) (cols : Nat := 84) : String := Id.run do
  if width == 0 || height == 0 || rgbBytes.size < width * height * 3 then
    return ""
  let safeCols := Nat.max 16 cols
  -- Terminal character cells have ~1:2 aspect ratio, so 2 half-block subpixels/row ≈ square pixels!
  let subRowsRaw := (safeCols * height) / Nat.max 1 width
  let charRows := Nat.max 8 ((subRowsRaw + 1) / 2)
  let subRows := charRows * 2
  let mut out := ""
  for cy in [0:charRows] do
    let topSub := cy * 2
    let botSub := cy * 2 + 1
    let vt0 := topSub.toFloat / subRows.toFloat
    let vt1 := (topSub + 1).toFloat / subRows.toFloat
    let vb0 := botSub.toFloat / subRows.toFloat
    let vb1 := (botSub + 1).toFloat / subRows.toFloat
    let mut line := "  "
    for cx in [0:safeCols] do
      let u0 := cx.toFloat / safeCols.toFloat
      let u1 := (cx + 1).toFloat / safeCols.toFloat
      let (tr, tg, tb) := sampleBoxRGB width height rgbBytes u0 vt0 u1 vt1
      let (br, bg, bb) := sampleBoxRGB width height rgbBytes u0 vb0 u1 vb1
      line := line ++ s!"\x1b[38;2;{tr};{tg};{tb}m\x1b[48;2;{br};{bg};{bb}m▀"
    out := out ++ line ++ "\x1b[0m\n"
  return out

end TheMeanLeanRayTracingMachine
