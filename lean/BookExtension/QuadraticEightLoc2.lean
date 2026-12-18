import BookExtension.QuadraticEightLoc2Part0
import BookExtension.QuadraticEightLoc2Part1
import BookExtension.QuadraticEightLoc2Part2
import BookExtension.QuadraticEightLoc2Part3

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partEightLoc2 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc20_0) pieceEightLoc20_1) pieceEightLoc20_2) pieceEightLoc20_3) pieceEightLoc20_4) pieceEightLoc20_5) pieceEightLoc20_6) pieceEightLoc20_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc21_0) pieceEightLoc21_1) pieceEightLoc21_2) pieceEightLoc21_3) pieceEightLoc21_4) pieceEightLoc21_5) pieceEightLoc21_6) pieceEightLoc21_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc22_0) pieceEightLoc22_1) pieceEightLoc22_2) pieceEightLoc22_3) pieceEightLoc22_4) pieceEightLoc22_5) pieceEightLoc22_6) pieceEightLoc22_7)⟩

theorem paidEightLoc2 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partEightLoc2 := by
  have e0 : combine chunkEightLoc20 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc20_0) pieceEightLoc20_1) pieceEightLoc20_2) pieceEightLoc20_3) pieceEightLoc20_4) pieceEightLoc20_5) pieceEightLoc20_6) pieceEightLoc20_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc20) eqEightLoc20_0) eqEightLoc20_1) eqEightLoc20_2) eqEightLoc20_3) eqEightLoc20_4) eqEightLoc20_5) eqEightLoc20_6) eqEightLoc20_7)
  have e1 : combine chunkEightLoc21 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc21_0) pieceEightLoc21_1) pieceEightLoc21_2) pieceEightLoc21_3) pieceEightLoc21_4) pieceEightLoc21_5) pieceEightLoc21_6) pieceEightLoc21_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc21) eqEightLoc21_0) eqEightLoc21_1) eqEightLoc21_2) eqEightLoc21_3) eqEightLoc21_4) eqEightLoc21_5) eqEightLoc21_6) eqEightLoc21_7)
  have e2 : combine chunkEightLoc22 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc22_0) pieceEightLoc22_1) pieceEightLoc22_2) pieceEightLoc22_3) pieceEightLoc22_4) pieceEightLoc22_5) pieceEightLoc22_6) pieceEightLoc22_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc22) eqEightLoc22_0) eqEightLoc22_1) eqEightLoc22_2) eqEightLoc22_3) eqEightLoc22_4) eqEightLoc22_5) eqEightLoc22_6) eqEightLoc22_7)
  have eq : (⟨combine chunkEightLoc20 8, combine chunkEightLoc21 8, combine chunkEightLoc22 8⟩ : BookPoly) = partEightLoc2 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=2) (by decide) (l:=rowEightLoc2) (by decide)

end BookExtension.Flags
