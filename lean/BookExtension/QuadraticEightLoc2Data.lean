import BookExtension.QuadraticEightData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowEightLoc2 : List (Cap × ℕ) := [
    (⟨1, 2, 2620753328⟩, 0x8352803080257fe780257fe780047ff2),
    (⟨0, 2, 1769763286⟩, 0x823b7ff87cae80158091800c80087feb),
    (⟨1, 2, 329603480402⟩, 0x7f9c7ffb7ff480047ff4800480008003),
    (⟨1, 2, 514929393478⟩, 0x7f9c7ffb7ff9800a7ff9800a7ff77fff),
    (⟨1, 2, 28411121626⟩, 0x7f9c7fe97fe77ffb7fe77ffb8019800a),
    (⟨0, 2, 430310455094⟩, 0x806480067ff780127fde800a7ffa7ff9),
    (⟨1, 2, 167004510⟩, 0x7e0c7f387f62805b7f62805b801e800e),
    (⟨1, 2, 11122924824⟩, 0x81f47fac802180048021800480227fee),
    (⟨1, 2, 742566⟩, 0x8125818b81f4803481f480347e697f4d),
    (⟨1, 2, 47639777694⟩, 0x7e0c80217fc6800a7fc6800a7fee8013),
    (⟨1, 2, 212764540⟩, 0x81f47fbc8111809a8111809a7f1c7f5f),
    (⟨0, 2, 1902246100⟩, 0x81f480017f0680187fed800a7fff7ff6),
    (⟨1, 2, 375036896⟩, 0x7ec481f480448001804480017ef27fdf),
    (⟨0, 2, 16279651772⟩, 0x7f087ff381f480027f947ffc800d8002),
    (⟨0, 2, 27035455496⟩, 0x81f4800b7f4580267fd780107ff57ff1),
    (⟨1, 2, 427988814⟩, 0x81f48052805c7ff0805c7ff07fd97fe1),
    (⟨0, 2, 13827298624⟩, 0x7e0c8008817c7ff77fd37ffd7ff88007)]

def chunkEightLoc20 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 2) rowEightLoc2 x y z).lo)

def chunkEightLoc21 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 2) rowEightLoc2 x y z).mid)

def chunkEightLoc22 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[2]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 2) rowEightLoc2 x y z).hi)

end BookExtension.Flags
