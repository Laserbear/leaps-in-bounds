import BookExtension.QuadraticEightData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowEightLoc0 : List (Cap × ℕ) := [
    (⟨1, 2, 6820668⟩, 0x7cae7e1c82258191822581917dcd7ef5),
    (⟨1, 2, 3861840⟩, 0x7c7c7f4f824a7dd1824a7dd18111812c),
    (⟨1, 2, 1521412320⟩, 0x7f9c7fef804a800f804a800f7fbf7ff2),
    (⟨1, 2, 60001024⟩, 0x81f481b67f087fc47f087fc4801b8017),
    (⟨1, 2, 892948⟩, 0x7e82806181627e0c81627e0c80d0810a),
    (⟨1, 2, 116738248⟩, 0x7e0c7e0f808980da808980da7f647fc3),
    (⟨1, 2, 68645706⟩, 0x7f447e0c7fe57feb7fe57feb81188041)]

def chunkEightLoc00 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 0) rowEightLoc0 x y z).lo)

def chunkEightLoc01 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 0) rowEightLoc0 x y z).mid)

def chunkEightLoc02 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 0) rowEightLoc0 x y z).hi)

end BookExtension.Flags
