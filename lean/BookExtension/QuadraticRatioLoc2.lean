import BookExtension.QuadraticRatioLoc2Part0
import BookExtension.QuadraticRatioLoc2Part1
import BookExtension.QuadraticRatioLoc2Part2
import BookExtension.QuadraticRatioLoc2Part3

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partRatioLoc2 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc20_0) pieceRatioLoc20_1) pieceRatioLoc20_2) pieceRatioLoc20_3) pieceRatioLoc20_4) pieceRatioLoc20_5) pieceRatioLoc20_6) pieceRatioLoc20_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc21_0) pieceRatioLoc21_1) pieceRatioLoc21_2) pieceRatioLoc21_3) pieceRatioLoc21_4) pieceRatioLoc21_5) pieceRatioLoc21_6) pieceRatioLoc21_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc22_0) pieceRatioLoc22_1) pieceRatioLoc22_2) pieceRatioLoc22_3) pieceRatioLoc22_4) pieceRatioLoc22_5) pieceRatioLoc22_6) pieceRatioLoc22_7)⟩

theorem paidRatioLoc2 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partRatioLoc2 := by
  have e0 : combine chunkRatioLoc20 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc20_0) pieceRatioLoc20_1) pieceRatioLoc20_2) pieceRatioLoc20_3) pieceRatioLoc20_4) pieceRatioLoc20_5) pieceRatioLoc20_6) pieceRatioLoc20_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc20) eqRatioLoc20_0) eqRatioLoc20_1) eqRatioLoc20_2) eqRatioLoc20_3) eqRatioLoc20_4) eqRatioLoc20_5) eqRatioLoc20_6) eqRatioLoc20_7)
  have e1 : combine chunkRatioLoc21 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc21_0) pieceRatioLoc21_1) pieceRatioLoc21_2) pieceRatioLoc21_3) pieceRatioLoc21_4) pieceRatioLoc21_5) pieceRatioLoc21_6) pieceRatioLoc21_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc21) eqRatioLoc21_0) eqRatioLoc21_1) eqRatioLoc21_2) eqRatioLoc21_3) eqRatioLoc21_4) eqRatioLoc21_5) eqRatioLoc21_6) eqRatioLoc21_7)
  have e2 : combine chunkRatioLoc22 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc22_0) pieceRatioLoc22_1) pieceRatioLoc22_2) pieceRatioLoc22_3) pieceRatioLoc22_4) pieceRatioLoc22_5) pieceRatioLoc22_6) pieceRatioLoc22_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc22) eqRatioLoc22_0) eqRatioLoc22_1) eqRatioLoc22_2) eqRatioLoc22_3) eqRatioLoc22_4) eqRatioLoc22_5) eqRatioLoc22_6) eqRatioLoc22_7)
  have eq : (⟨combine chunkRatioLoc20 8, combine chunkRatioLoc21 8, combine chunkRatioLoc22 8⟩ : BookPoly) = partRatioLoc2 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=2) (by decide) (l:=rowRatioLoc2) (by decide)

end BookExtension.Flags
