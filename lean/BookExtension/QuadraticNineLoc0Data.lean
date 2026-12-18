import BookExtension.QuadraticNineData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowNineLoc0 : List (Cap × ℕ) := [
    (⟨1, 2, 1087055919⟩, 0x8078805a7fd07fee7fd07fee7ffe8008),
    (⟨1, 2, 47632095⟩, 0x7fcb7f887ff580257ff58025800d7ff9),
    (⟨1, 2, 1151232507⟩, 0x801280787ff37fe37ff37fe380008011),
    (⟨1, 2, 25819983⟩, 0x806080337fc880217fc880217f888008),
    (⟨1, 2, 270067932⟩, 0x80787ff07fd880047fd88004800e7ffc),
    (⟨1, 2, 148910715⟩, 0x7fce7f887ff580387ff580387fce7ff8)]

def chunkNineLoc00 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 0) rowNineLoc0 x y z).lo)

def chunkNineLoc01 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 0) rowNineLoc0 x y z).mid)

def chunkNineLoc02 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[0]?.getD []) (fun x y z => (locQuads rayNine 3 (get S5_3 0) rowNineLoc0 x y z).hi)

end BookExtension.Flags
