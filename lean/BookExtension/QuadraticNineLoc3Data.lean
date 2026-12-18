import BookExtension.QuadraticNineData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowNineLoc3 : List (Cap × ℕ) := [
    (⟨1, 2, 1268743563⟩, 0x7f5a7f4c7f53800e7f53800e80137fff),
    (⟨1, 2, 91602021780⟩, 0x7f4c801480118000801180007ff8800f),
    (⟨1, 2, 3398160645⟩, 0x8000800080b47feb7f4c801580008000),
    (⟨1, 2, 14119231590⟩, 0x7f4c7fe87fe37ffa7fe37ffa80917fef),
    (⟨1, 2, 148832795160⟩, 0x7f4c80087fee80057fee800580007fff),
    (⟨1, 2, 29828193129⟩, 0x80b48021800c8001800c80017fc8801f),
    (⟨1, 2, 6693594759⟩, 0x8078800080437ff180437ff17ff28015)]

def chunkNineLoc30 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 3) rowNineLoc3 x y z).lo)

def chunkNineLoc31 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 3) rowNineLoc3 x y z).mid)

def chunkNineLoc32 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[3]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 3) rowNineLoc3 x y z).hi)

end BookExtension.Flags
