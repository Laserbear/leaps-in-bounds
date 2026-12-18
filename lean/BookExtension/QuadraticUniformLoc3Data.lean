import BookExtension.QuadraticUniformData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowUniformLoc3 : List (Cap × ℕ) := [
    (⟨1, 2, 5973112532486⟩, 0x8000800080b480247f4c7fdc80008000),
    (⟨1, 2, 3434482372677⟩, 0x7f4c7fdf7fde7fff7fde7fff80267fee),
    (⟨1, 2, 6547594590⟩, 0x7cec83847ffe80147ffe801481697e7e),
    (⟨1, 2, 148941738388⟩, 0x7c7c7f447f4780117f47801180607fd6),
    (⟨1, 2, 505500021009⟩, 0x804483847dda801a7dda801a7f6e8088),
    (⟨1, 2, 296413649042⟩, 0x809083847f8880007f8880007ff87fed),
    (⟨1, 2, 2107334059204⟩, 0x7c7c7f07803f8001803f800180108001),
    (⟨1, 2, 352934556650⟩, 0x820c7c7c812d7fed812d7fed7f938065),
    (⟨1, 2, 81501821416⟩, 0x7f867fc7808c7ff0808c7ff080767f94)]

def chunkUniformLoc30 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 3) rowUniformLoc3 x y z).lo)

def chunkUniformLoc31 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 3) rowUniformLoc3 x y z).mid)

def chunkUniformLoc32 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayUniform 3 (get S5_3 3) rowUniformLoc3 x y z).hi)

end BookExtension.Flags
