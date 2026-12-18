import BookExtension.QuadraticEightLoc0Part0
import BookExtension.QuadraticEightLoc0Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partEightLoc0 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc00_0) pieceEightLoc00_1) pieceEightLoc00_2) pieceEightLoc00_3) pieceEightLoc00_4) pieceEightLoc00_5) pieceEightLoc00_6) pieceEightLoc00_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc01_0) pieceEightLoc01_1) pieceEightLoc01_2) pieceEightLoc01_3) pieceEightLoc01_4) pieceEightLoc01_5) pieceEightLoc01_6) pieceEightLoc01_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc02_0) pieceEightLoc02_1) pieceEightLoc02_2) pieceEightLoc02_3) pieceEightLoc02_4) pieceEightLoc02_5) pieceEightLoc02_6) pieceEightLoc02_7)⟩

theorem paidEightLoc0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partEightLoc0 := by
  have e0 : combine chunkEightLoc00 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc00_0) pieceEightLoc00_1) pieceEightLoc00_2) pieceEightLoc00_3) pieceEightLoc00_4) pieceEightLoc00_5) pieceEightLoc00_6) pieceEightLoc00_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc00) eqEightLoc00_0) eqEightLoc00_1) eqEightLoc00_2) eqEightLoc00_3) eqEightLoc00_4) eqEightLoc00_5) eqEightLoc00_6) eqEightLoc00_7)
  have e1 : combine chunkEightLoc01 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc01_0) pieceEightLoc01_1) pieceEightLoc01_2) pieceEightLoc01_3) pieceEightLoc01_4) pieceEightLoc01_5) pieceEightLoc01_6) pieceEightLoc01_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc01) eqEightLoc01_0) eqEightLoc01_1) eqEightLoc01_2) eqEightLoc01_3) eqEightLoc01_4) eqEightLoc01_5) eqEightLoc01_6) eqEightLoc01_7)
  have e2 : combine chunkEightLoc02 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc02_0) pieceEightLoc02_1) pieceEightLoc02_2) pieceEightLoc02_3) pieceEightLoc02_4) pieceEightLoc02_5) pieceEightLoc02_6) pieceEightLoc02_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc02) eqEightLoc02_0) eqEightLoc02_1) eqEightLoc02_2) eqEightLoc02_3) eqEightLoc02_4) eqEightLoc02_5) eqEightLoc02_6) eqEightLoc02_7)
  have eq : (⟨combine chunkEightLoc00 8, combine chunkEightLoc01 8, combine chunkEightLoc02 8⟩ : BookPoly) = partEightLoc0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=0) (by decide) (l:=rowEightLoc0) (by decide)

end BookExtension.Flags
