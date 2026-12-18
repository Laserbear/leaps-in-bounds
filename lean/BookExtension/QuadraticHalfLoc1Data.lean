import BookExtension.QuadraticHalfData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowHalfLoc1 : List (Cap × ℕ) := [
    (⟨0, 1, 8006274688⟩, 0x80697fe87fe880137f88801880187ff0),
    (⟨0, 1, 17636000112⟩, 0x7f5d80028002801380b47ffe7ffe7ff7),
    (⟨1, 2, 24531144146⟩, 0x80287fda7ffb800e807880057ff77ff8),
    (⟨0, 1, 14515311850⟩, 0x7f56801e801e8030808c7fe27fe27ff4),
    (⟨0, 1, 1802340768⟩, 0x7f8d8025802580aa80987fdb7fdb7fc3),
    (⟨0, 1, 9049192⟩, 0x7f8d7f4c7f4c7f66800380b480b4800e),
    (⟨1, 2, 123540234⟩, 0x7fde7ff280037fed7f9c7ffd80218008),
    (⟨0, 1, 456736373⟩, 0x7fc7800b800b801c80647ff57ff57ff7),
    (⟨1, 2, 1853859294⟩, 0x7f9c8027801d7fb680097fe38028800d),
    (⟨1, 2, 65695995⟩, 0x80997ff37fe5804e7e0c801b80327fe7),
    (⟨0, 1, 33259083⟩, 0x7e0c8090809081a280ea7f707f707f7a),
    (⟨1, 2, 861242336⟩, 0x7fad7fcb80217f9d81f47fdf80207fff),
    (⟨1, 2, 645155034⟩, 0x80a57fec800a806581f47ff67f817fe2),
    (⟨0, 1, 2280606⟩, 0x819280e380e381f480307f1d7f1d7f57)]

def chunkHalfLoc10 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 1) rowHalfLoc1 x y z).lo)

def chunkHalfLoc11 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 1) rowHalfLoc1 x y z).mid)

def chunkHalfLoc12 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 1) rowHalfLoc1 x y z).hi)

end BookExtension.Flags
