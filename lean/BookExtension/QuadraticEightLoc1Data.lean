import BookExtension.QuadraticEightData

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def rowEightLoc1 : List (Cap × ℕ) := [
    (⟨1, 2, 221884522⟩, 0x7ec7818980537f7f7cae7fad80238047),
    (⟨0, 1, 27594822418⟩, 0x7f5d80028002801380b47ffe7ffe7ff7),
    (⟨0, 1, 51817780744⟩, 0x7f86800a800a8001808c7ff67ff68002),
    (⟨0, 1, 57005436094⟩, 0x80647fff7fff7fe17ff580018001800a),
    (⟨0, 1, 13474312386⟩, 0x80107fe97fe980648018801780177fcb),
    (⟨1, 2, 60460132680⟩, 0x7fd98026800a7fef7f9c7ff680098009),
    (⟨1, 2, 1237505032⟩, 0x80d87f2a7fda806281f480267fdb7fd1),
    (⟨1, 2, 889120940⟩, 0x80c77f5e7fe4803a81f4801c7fe97fce),
    (⟨0, 1, 1061919752⟩, 0x7e937fff7fff805581f4800180017fd5)]

def chunkEightLoc10 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 1) rowEightLoc1 x y z).lo)

def chunkEightLoc11 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 1) rowEightLoc1 x y z).mid)

def chunkEightLoc12 : ℕ → Packet :=
  thirdLine 3 E5_4 E5_5 (E5_3[1]?.getD []) (fun x y z => (locQuads rayEight 3 (get S5_3 1) rowEightLoc1 x y z).hi)

end BookExtension.Flags
