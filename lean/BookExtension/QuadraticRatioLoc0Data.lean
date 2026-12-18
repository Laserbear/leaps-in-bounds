import BookExtension.QuadraticRatioData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowRatioLoc0 : List (Cap × ℕ) := [
    (⟨1, 2, 3066554681⟩, 0x80037f9c7fe380147fe3801480258004),
    (⟨1, 2, 6718447136⟩, 0x7fd37f9c80068031800680317fef7ff0),
    (⟨1, 2, 190089365⟩, 0x7ffb7e0c7f6e80737f6e807380938014),
    (⟨1, 2, 31857771⟩, 0x7e0c7f4f81517fa481517fa47fb68036),
    (⟨1, 2, 86857069⟩, 0x80cb7ecb7f277f117f277f1181f480c8),
    (⟨1, 2, 112196898⟩, 0x7ffe7e0c7f5b80a37f5b80a380797ffb)]

def chunkRatioLoc00 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 0) rowRatioLoc0 x y z).lo)

def chunkRatioLoc01 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 0) rowRatioLoc0 x y z).mid)

def chunkRatioLoc02 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayRatio 3 (get S5_3 0) rowRatioLoc0 x y z).hi)

end BookExtension.Flags
