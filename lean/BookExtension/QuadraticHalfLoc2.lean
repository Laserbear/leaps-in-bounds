import BookExtension.QuadraticHalfLoc2Part0
import BookExtension.QuadraticHalfLoc2Part1
import BookExtension.QuadraticHalfLoc2Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partHalfLoc2 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc20_0) pieceHalfLoc20_1) pieceHalfLoc20_2) pieceHalfLoc20_3) pieceHalfLoc20_4) pieceHalfLoc20_5) pieceHalfLoc20_6) pieceHalfLoc20_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc21_0) pieceHalfLoc21_1) pieceHalfLoc21_2) pieceHalfLoc21_3) pieceHalfLoc21_4) pieceHalfLoc21_5) pieceHalfLoc21_6) pieceHalfLoc21_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc22_0) pieceHalfLoc22_1) pieceHalfLoc22_2) pieceHalfLoc22_3) pieceHalfLoc22_4) pieceHalfLoc22_5) pieceHalfLoc22_6) pieceHalfLoc22_7)⟩

theorem paidHalfLoc2 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partHalfLoc2 := by
  have e0 : combine chunkHalfLoc20 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc20_0) pieceHalfLoc20_1) pieceHalfLoc20_2) pieceHalfLoc20_3) pieceHalfLoc20_4) pieceHalfLoc20_5) pieceHalfLoc20_6) pieceHalfLoc20_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc20) eqHalfLoc20_0) eqHalfLoc20_1) eqHalfLoc20_2) eqHalfLoc20_3) eqHalfLoc20_4) eqHalfLoc20_5) eqHalfLoc20_6) eqHalfLoc20_7)
  have e1 : combine chunkHalfLoc21 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc21_0) pieceHalfLoc21_1) pieceHalfLoc21_2) pieceHalfLoc21_3) pieceHalfLoc21_4) pieceHalfLoc21_5) pieceHalfLoc21_6) pieceHalfLoc21_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc21) eqHalfLoc21_0) eqHalfLoc21_1) eqHalfLoc21_2) eqHalfLoc21_3) eqHalfLoc21_4) eqHalfLoc21_5) eqHalfLoc21_6) eqHalfLoc21_7)
  have e2 : combine chunkHalfLoc22 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc22_0) pieceHalfLoc22_1) pieceHalfLoc22_2) pieceHalfLoc22_3) pieceHalfLoc22_4) pieceHalfLoc22_5) pieceHalfLoc22_6) pieceHalfLoc22_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc22) eqHalfLoc22_0) eqHalfLoc22_1) eqHalfLoc22_2) eqHalfLoc22_3) eqHalfLoc22_4) eqHalfLoc22_5) eqHalfLoc22_6) eqHalfLoc22_7)
  have eq : (⟨combine chunkHalfLoc20 8, combine chunkHalfLoc21 8, combine chunkHalfLoc22 8⟩ : BookPoly) = partHalfLoc2 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=2) (by decide) (l:=rowHalfLoc2) (by decide)

end BookExtension.Flags
