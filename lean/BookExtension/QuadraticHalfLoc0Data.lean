import BookExtension.QuadraticHalfData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowHalfLoc0 : List (Cap × ℕ) := [
    (⟨1, 2, 130587381⟩, 0x7f5c7f56807c7fee807c7fee80307ff5),
    (⟨1, 2, 15136995⟩, 0x808c80747fd580567fd580567fa17fbc),
    (⟨1, 2, 96909958⟩, 0x80397fd67ff27fd27ff27fd28064800e),
    (⟨1, 2, 69562471⟩, 0x8064803b7fcb7fe67fcb7fe680208010),
    (⟨1, 2, 3524389⟩, 0x81ad81f47f3d801a7f3d801a7f697fea),
    (⟨1, 2, 32844623⟩, 0x7e0c7ee0810f7ff7810f7ff77fd28009),
    (⟨1, 2, 75884573⟩, 0x81f4814c7eb17fdf7eb17fdf80478036),
    (⟨1, 2, 13509605⟩, 0x81f481737f127fb87f127fb880438020)]

def chunkHalfLoc00 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 0) rowHalfLoc0 x y z).lo)

def chunkHalfLoc01 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 0) rowHalfLoc0 x y z).mid)

def chunkHalfLoc02 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayHalf 3 (get S5_3 0) rowHalfLoc0 x y z).hi)

end BookExtension.Flags
