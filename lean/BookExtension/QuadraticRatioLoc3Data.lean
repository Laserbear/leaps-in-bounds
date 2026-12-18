import BookExtension.QuadraticRatioData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowRatioLoc3 : List (Cap × ℕ) := [
    (⟨1, 2, 199143836670⟩, 0x7f88800f800d8003800d80037fed8002),
    (⟨1, 2, 4377420936⟩, 0x834a7ea083527f9083527f9081687ea9),
    (⟨1, 2, 23261017799⟩, 0x7fd080aa7fde800a7fde800a7fc18015),
    (⟨1, 2, 22142913917⟩, 0x7c7c7f07803f8001803f800180108001),
    (⟨1, 2, 2815449336⟩, 0x8000800080b47fbb7f4c804580008000),
    (⟨1, 2, 5274336885⟩, 0x800080007f4c7f6680b4809a80008000),
    (⟨1, 2, 4070886753792⟩, 0x7f9c802d7fe480067fe480067fea800e),
    (⟨1, 2, 101304555546⟩, 0x81f47fd0807d7fea807d7fea80007fe7),
    (⟨1, 2, 25053937702⟩, 0x81f48172818f7fd8818f7fd87fb77fc4),
    (⟨1, 2, 20067666987⟩, 0x7e0c802a800a8001800a800180028000),
    (⟨1, 2, 6048619859⟩, 0x81f47fea81657fd881657fd87f10803f),
    (⟨1, 2, 40297856098⟩, 0x800080007e0c7efa81f4810680008000),
    (⟨1, 2, 161370927444⟩, 0x81f480057ff97ffe7ff97ffe80018000)]

def chunkRatioLoc30 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 3) rowRatioLoc3 x y z).lo)

def chunkRatioLoc31 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 3) rowRatioLoc3 x y z).mid)

def chunkRatioLoc32 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 3) rowRatioLoc3 x y z).hi)

end BookExtension.Flags
