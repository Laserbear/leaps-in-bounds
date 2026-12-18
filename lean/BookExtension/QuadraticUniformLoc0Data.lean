import BookExtension.QuadraticUniformData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowUniformLoc0 : List (Cap × ℕ) := [
    (⟨1, 2, 215869552⟩, 0x7e99838481957ff781957ff77d6f7fbd),
    (⟨1, 2, 19252028⟩, 0x7df5800c7e7d7cea7e7d7cea81e78384),
    (⟨1, 2, 1564029⟩, 0x82f27f9f7c7c81117c7c811180c78034),
    (⟨1, 2, 153648814⟩, 0x7c7c7f4f824a7dd1824a7dd18111812c),
    (⟨1, 2, 1045869868⟩, 0x808c80747fd580567fd580567fa17fbc)]

def chunkUniformLoc00 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 0) rowUniformLoc0 x y z).lo)

def chunkUniformLoc01 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 0) rowUniformLoc0 x y z).mid)

def chunkUniformLoc02 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 0) rowUniformLoc0 x y z).hi)

end BookExtension.Flags
