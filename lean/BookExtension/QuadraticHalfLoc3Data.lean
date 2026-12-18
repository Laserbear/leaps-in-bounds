import BookExtension.QuadraticHalfData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowHalfLoc3 : List (Cap × ℕ) := [
    (⟨1, 2, 62220598480⟩, 0x80008000807880297f887fd780008000),
    (⟨1, 2, 35929998673⟩, 0x80aa804e80447ff980447ff97fd4800a),
    (⟨1, 2, 38907176389⟩, 0x7f6580aa7f6c80177f6c80177fe28011),
    (⟨1, 2, 371724203546⟩, 0x7f4c7ffa7fec80027fec800280038007),
    (⟨1, 2, 28524293380⟩, 0x7fd080aa7fde800a7fde800a7fc18015),
    (⟨1, 2, 26177209355⟩, 0x8000800080b480247f4c7fdc80008000),
    (⟨1, 2, 1835123140⟩, 0x81f4805a7f80800b7f80800b801d7fe2),
    (⟨1, 2, 11234744718⟩, 0x81337e0c80747fe580747fe580857fd8)]

def chunkHalfLoc30 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 3) rowHalfLoc3 x y z).lo)

def chunkHalfLoc31 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 3) rowHalfLoc3 x y z).mid)

def chunkHalfLoc32 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 3) rowHalfLoc3 x y z).hi)

end BookExtension.Flags
