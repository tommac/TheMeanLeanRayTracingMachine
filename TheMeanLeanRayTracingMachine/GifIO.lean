/-
  TheMeanLeanRayTracingMachine.GifIO
  100% Pure-Lean Multi-Frame Animated `GIF89a` Encoder:
  - 256-entry perceptual `6 × 7 × 6` sRGB Global Color Table
  - Flicker-free `4 × 4` Bayer ordered spatial dithering
  - CompuServe variable-width (`9..12`-bit) LSB-first LZW dictionary compressor
  - Netscape 2.0 infinite looping Application Extension
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math

namespace TheMeanLeanRayTracingMachine

open FastArray

@[always_inline] private def pushGifU16LE (buf : ByteArray) (v : UInt16) : ByteArray :=
  (buf.push (v &&& 0xFF).toUInt8).push ((v >>> 8) &&& 0xFF).toUInt8

/-- Build the 768-byte Global Color Table (`6×7×6 = 252` perceptual RGB cube + 4 extra grays). -/
private def buildGifPalette256 : ByteArray := Id.run do
  let mut pal := ByteArray.emptyWithCapacity 768
  for r in [0:6] do
    let rv := UInt8.ofNat ((r * 255 + 2) / 5)
    for g in [0:7] do
      let gv := UInt8.ofNat ((g * 255 + 3) / 6)
      for b in [0:6] do
        let bv := UInt8.ofNat ((b * 255 + 2) / 5)
        pal := ((pal.push rv).push gv).push bv
  for k in [0:4] do
    let gray := UInt8.ofNat (36 + k * 60)
    pal := ((pal.push gray).push gray).push gray
  return pal

private def bayer4x4 : Array Float := #[
  -0.46875,  0.03125, -0.34375,  0.15625,
   0.28125, -0.21875,  0.40625, -0.09375,
  -0.28125,  0.21875, -0.40625,  0.09375,
   0.46875, -0.03125,  0.34375, -0.15625
]

/-- Quantize `width × height × 3` RGB8 bytes to 8-bit palette indices using `4×4` Bayer dithering. -/
def quantizeFrameToPaletteIndices (width height : Nat) (rgbBytes : @& ByteArray) : ByteArray := Id.run do
  let numPix := width * height
  let mut indices := ByteArray.emptyWithCapacity numPix
  let bayer := bayer4x4
  for y in [0:height] do
    let byRow := (y % 4) * 4
    for x in [0:width] do
      let dither := bayer[byRow + (x % 4)]!
      let base := USize.ofNat ((y * width + x) * 3)
      let rf := (bget rgbBytes base).toFloat / 255.0
      let gf := (bget rgbBytes (base + 1)).toFloat / 255.0
      let bf := (bget rgbBytes (base + 2)).toFloat / 255.0
      let rq := (fclamp (rf * 5.0 + dither + 0.5) 0.0 5.0).toUInt8.toNat
      let gq := (fclamp (gf * 6.0 + dither + 0.5) 0.0 6.0).toUInt8.toNat
      let bq := (fclamp (bf * 5.0 + dither + 0.5) 0.0 5.0).toUInt8.toNat
      let palIdx := UInt8.ofNat (Nat.min 251 (rq * 42 + gq * 6 + bq))
      indices := indices.push palIdx
  return indices

/-- Compress 8-bit palette index stream using CompuServe GIF variable-width (`9..12`-bit) LZW. -/
private def lzwCompressGifIndices (indices : @& ByteArray) : ByteArray := Id.run do
  let clearCode : UInt32 := 256
  let eoiCode   : UInt32 := 257
  let dictSize  : Nat    := 4096 * 256
  let mut dict : Array UInt16 := Array.replicate dictSize 0
  let mut outBytes := ByteArray.emptyWithCapacity (indices.size / 2 + 64)

  let mut bitBuf   : UInt32 := 0
  let mut bitCount : UInt32 := 0
  let mut codeBits : UInt32 := 9
  let mut maxCode1 : UInt32 := 512
  let mut nextCode : UInt32 := 258

  -- Helper to push one variable-width LSB-first LZW code
  -- Inline macro-like state updates inside loop for clarity & speed:
  -- 1. Emit initial `clearCode` (9 bits)
  bitBuf := bitBuf ||| (clearCode <<< bitCount)
  bitCount := bitCount + codeBits
  while bitCount >= 8 do
    outBytes := outBytes.push (bitBuf &&& 0xFF).toUInt8
    bitBuf := bitBuf >>> 8
    bitCount := bitCount - 8

  if indices.size > 0 then
    let mut prefixCode : UInt32 := (bget indices 0).toUInt32
    for i in [1:indices.size] do
      let k := (bget indices (USize.ofNat i)).toUInt32
      let key := (prefixCode.toNat <<< 8) ||| k.toNat
      let hit := dict[key]!
      if hit != 0 then
        prefixCode := hit.toUInt32
      else
        -- Emit `prefixCode` at current `codeBits`
        bitBuf := bitBuf ||| (prefixCode <<< bitCount)
        bitCount := bitCount + codeBits
        while bitCount >= 8 do
          outBytes := outBytes.push (bitBuf &&& 0xFF).toUInt8
          bitBuf := bitBuf >>> 8
          bitCount := bitCount - 8

        if nextCode < 4096 then
          dict := dict.set! key (UInt16.ofNat nextCode.toNat)
          if nextCode == maxCode1 && codeBits < 12 then
            codeBits := codeBits + 1
            maxCode1 := maxCode1 <<< 1
          nextCode := nextCode + 1
        else
          -- Dictionary full (`4096`): emit `clearCode` at 12 bits and reset dictionary!
          bitBuf := bitBuf ||| (clearCode <<< bitCount)
          bitCount := bitCount + codeBits
          while bitCount >= 8 do
            outBytes := outBytes.push (bitBuf &&& 0xFF).toUInt8
            bitBuf := bitBuf >>> 8
            bitCount := bitCount - 8
          dict := Array.replicate dictSize 0
          codeBits := 9
          maxCode1 := 512
          nextCode := 258
        prefixCode := k

    -- Emit trailing `prefixCode`
    bitBuf := bitBuf ||| (prefixCode <<< bitCount)
    bitCount := bitCount + codeBits
    while bitCount >= 8 do
      outBytes := outBytes.push (bitBuf &&& 0xFF).toUInt8
      bitBuf := bitBuf >>> 8
      bitCount := bitCount - 8

  -- Emit `eoiCode` (`257`) and flush remaining partial byte
  bitBuf := bitBuf ||| (eoiCode <<< bitCount)
  bitCount := bitCount + codeBits
  while bitCount >= 8 do
    outBytes := outBytes.push (bitBuf &&& 0xFF).toUInt8
    bitBuf := bitBuf >>> 8
    bitCount := bitCount - 8
  if bitCount > 0 then
    outBytes := outBytes.push (bitBuf &&& 0xFF).toUInt8

  return outBytes

/-- Encode an array of RGB8 frames (`width × height × 3` each) into a looping animated `GIF89a` `ByteArray`.
    `delayCentisec` is delay per frame in `1/100 s` (e.g. `6` = ~16.7 FPS). -/
def encodeAnimatedGIF (width height : Nat) (framesRgb : @& Array ByteArray)
    (delayCentisec : Nat := 6) : ByteArray := Id.run do
  let w16 := UInt16.ofNat width
  let h16 := UInt16.ofNat height
  let delay16 := UInt16.ofNat (Nat.max 2 delayCentisec)

  let mut gif := ByteArray.emptyWithCapacity (1024 + framesRgb.size * (width * height / 2 + 64))
  -- 1. GIF89a Header & Logical Screen Descriptor
  gif := gif ++ "GIF89a".toUTF8
  gif := pushGifU16LE gif w16
  gif := pushGifU16LE gif h16
  gif := gif.push 0xF7 -- GCT present (1), 8-bit color res (111), sort (0), 256 entries (111)
  gif := gif.push 0x00 -- background color index
  gif := gif.push 0x00 -- pixel aspect ratio

  -- 2. 256-entry Global Color Table (768 bytes)
  gif := gif ++ buildGifPalette256

  -- 3. Netscape 2.0 Infinite Loop Application Extension (when >1 frame)
  if framesRgb.size > 1 then
    gif := ((gif.push 0x21).push 0xFF).push 0x0B
    gif := gif ++ "NETSCAPE2.0".toUTF8
    for b in (#[0x03, 0x01, 0x00, 0x00, 0x00] : Array UInt8) do
      gif := gif.push b

  -- 4. Encode each frame
  for frameRgb in framesRgb do
    -- Graphic Control Extension (`21 F9 04 04 <delayLE> 00 00`)
    gif := (((gif.push 0x21).push 0xF9).push 0x04).push 0x04
    gif := pushGifU16LE gif delay16
    gif := (gif.push 0x00).push 0x00

    -- Image Descriptor (`2C <left=0> <top=0> <w> <h> 00`)
    gif := gif.push 0x2C
    gif := pushGifU16LE gif 0
    gif := pushGifU16LE gif 0
    gif := pushGifU16LE gif w16
    gif := pushGifU16LE gif h16
    gif := gif.push 0x00

    -- LZW Image Data (`minCodeSize = 8` + sub-blocks <= 255B + `0x00` terminator)
    gif := gif.push 0x08
    let indices := quantizeFrameToPaletteIndices width height frameRgb
    let lzwStream := lzwCompressGifIndices indices
    let mut pos : Nat := 0
    while pos < lzwStream.size do
      let blk := Nat.min 255 (lzwStream.size - pos)
      gif := gif.push (UInt8.ofNat blk)
      gif := ByteArray.copySlice lzwStream pos gif gif.size blk false
      pos := pos + blk
    gif := gif.push 0x00

  -- 5. GIF Trailer (`0x3B`)
  gif := gif.push 0x3B
  return gif

def writeAnimatedGIF (path : System.FilePath) (width height : Nat)
    (framesRgb : @& Array ByteArray) (delayCentisec : Nat := 6) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path (encodeAnimatedGIF width height framesRgb delayCentisec)

end TheMeanLeanRayTracingMachine
