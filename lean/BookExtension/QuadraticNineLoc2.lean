import BookExtension.QuadraticNineLoc2Part0
import BookExtension.QuadraticNineLoc2Part1
import BookExtension.QuadraticNineLoc2Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partNineLoc2 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc20_0) pieceNineLoc20_1) pieceNineLoc20_2) pieceNineLoc20_3) pieceNineLoc20_4) pieceNineLoc20_5) pieceNineLoc20_6) pieceNineLoc20_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc21_0) pieceNineLoc21_1) pieceNineLoc21_2) pieceNineLoc21_3) pieceNineLoc21_4) pieceNineLoc21_5) pieceNineLoc21_6) pieceNineLoc21_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc22_0) pieceNineLoc22_1) pieceNineLoc22_2) pieceNineLoc22_3) pieceNineLoc22_4) pieceNineLoc22_5) pieceNineLoc22_6) pieceNineLoc22_7)⟩

theorem paidNineLoc2 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partNineLoc2 := by
  have e0 : combine chunkNineLoc20 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc20_0) pieceNineLoc20_1) pieceNineLoc20_2) pieceNineLoc20_3) pieceNineLoc20_4) pieceNineLoc20_5) pieceNineLoc20_6) pieceNineLoc20_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc20) eqNineLoc20_0) eqNineLoc20_1) eqNineLoc20_2) eqNineLoc20_3) eqNineLoc20_4) eqNineLoc20_5) eqNineLoc20_6) eqNineLoc20_7)
  have e1 : combine chunkNineLoc21 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc21_0) pieceNineLoc21_1) pieceNineLoc21_2) pieceNineLoc21_3) pieceNineLoc21_4) pieceNineLoc21_5) pieceNineLoc21_6) pieceNineLoc21_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc21) eqNineLoc21_0) eqNineLoc21_1) eqNineLoc21_2) eqNineLoc21_3) eqNineLoc21_4) eqNineLoc21_5) eqNineLoc21_6) eqNineLoc21_7)
  have e2 : combine chunkNineLoc22 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc22_0) pieceNineLoc22_1) pieceNineLoc22_2) pieceNineLoc22_3) pieceNineLoc22_4) pieceNineLoc22_5) pieceNineLoc22_6) pieceNineLoc22_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc22) eqNineLoc22_0) eqNineLoc22_1) eqNineLoc22_2) eqNineLoc22_3) eqNineLoc22_4) eqNineLoc22_5) eqNineLoc22_6) eqNineLoc22_7)
  have eq : (⟨combine chunkNineLoc20 8, combine chunkNineLoc21 8, combine chunkNineLoc22 8⟩ : BookPoly) = partNineLoc2 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=2) (by decide) (l:=rowNineLoc2) (by decide)

end BookExtension.Flags
