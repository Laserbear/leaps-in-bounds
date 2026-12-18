import BookExtension.QuadraticUniformLoc2Part0
import BookExtension.QuadraticUniformLoc2Part1
import BookExtension.QuadraticUniformLoc2Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partUniformLoc2 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc20_0) pieceUniformLoc20_1) pieceUniformLoc20_2) pieceUniformLoc20_3) pieceUniformLoc20_4) pieceUniformLoc20_5) pieceUniformLoc20_6) pieceUniformLoc20_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc21_0) pieceUniformLoc21_1) pieceUniformLoc21_2) pieceUniformLoc21_3) pieceUniformLoc21_4) pieceUniformLoc21_5) pieceUniformLoc21_6) pieceUniformLoc21_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc22_0) pieceUniformLoc22_1) pieceUniformLoc22_2) pieceUniformLoc22_3) pieceUniformLoc22_4) pieceUniformLoc22_5) pieceUniformLoc22_6) pieceUniformLoc22_7)⟩

theorem paidUniformLoc2 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partUniformLoc2 := by
  have e0 : combine chunkUniformLoc20 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc20_0) pieceUniformLoc20_1) pieceUniformLoc20_2) pieceUniformLoc20_3) pieceUniformLoc20_4) pieceUniformLoc20_5) pieceUniformLoc20_6) pieceUniformLoc20_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc20) eqUniformLoc20_0) eqUniformLoc20_1) eqUniformLoc20_2) eqUniformLoc20_3) eqUniformLoc20_4) eqUniformLoc20_5) eqUniformLoc20_6) eqUniformLoc20_7)
  have e1 : combine chunkUniformLoc21 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc21_0) pieceUniformLoc21_1) pieceUniformLoc21_2) pieceUniformLoc21_3) pieceUniformLoc21_4) pieceUniformLoc21_5) pieceUniformLoc21_6) pieceUniformLoc21_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc21) eqUniformLoc21_0) eqUniformLoc21_1) eqUniformLoc21_2) eqUniformLoc21_3) eqUniformLoc21_4) eqUniformLoc21_5) eqUniformLoc21_6) eqUniformLoc21_7)
  have e2 : combine chunkUniformLoc22 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc22_0) pieceUniformLoc22_1) pieceUniformLoc22_2) pieceUniformLoc22_3) pieceUniformLoc22_4) pieceUniformLoc22_5) pieceUniformLoc22_6) pieceUniformLoc22_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc22) eqUniformLoc22_0) eqUniformLoc22_1) eqUniformLoc22_2) eqUniformLoc22_3) eqUniformLoc22_4) eqUniformLoc22_5) eqUniformLoc22_6) eqUniformLoc22_7)
  have eq : (⟨combine chunkUniformLoc20 8, combine chunkUniformLoc21 8, combine chunkUniformLoc22 8⟩ : BookPoly) = partUniformLoc2 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=2) (by decide) (l:=rowUniformLoc2) (by decide)

end BookExtension.Flags
