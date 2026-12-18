import BookExtension.QuadraticNinePair1Part0
import BookExtension.QuadraticNinePair1Part1
import BookExtension.QuadraticNinePair1Part2
import BookExtension.QuadraticNinePair1Part3
import BookExtension.QuadraticNinePair1Part4
import BookExtension.QuadraticNinePair1Part5

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partNinePair1 : BookPoly := ⟨(plus (plus (plus (plus blank pieceNinePair10_0) pieceNinePair10_1) pieceNinePair10_2) pieceNinePair10_3),
  (plus (plus (plus (plus blank pieceNinePair11_0) pieceNinePair11_1) pieceNinePair11_2) pieceNinePair11_3),
  (plus (plus (plus (plus blank pieceNinePair12_0) pieceNinePair12_1) pieceNinePair12_2) pieceNinePair12_3)⟩

theorem paidNinePair1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partNinePair1 := by
  have e0 : combine chunkNinePair10 4 = (plus (plus (plus (plus blank pieceNinePair10_0) pieceNinePair10_1) pieceNinePair10_2) pieceNinePair10_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkNinePair10) eqNinePair10_0) eqNinePair10_1) eqNinePair10_2) eqNinePair10_3)
  have e1 : combine chunkNinePair11 4 = (plus (plus (plus (plus blank pieceNinePair11_0) pieceNinePair11_1) pieceNinePair11_2) pieceNinePair11_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkNinePair11) eqNinePair11_0) eqNinePair11_1) eqNinePair11_2) eqNinePair11_3)
  have e2 : combine chunkNinePair12 4 = (plus (plus (plus (plus blank pieceNinePair12_0) pieceNinePair12_1) pieceNinePair12_2) pieceNinePair12_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkNinePair12) eqNinePair12_0) eqNinePair12_1) eqNinePair12_2) eqNinePair12_3)
  have eq : (⟨combine chunkNinePair10 4, combine chunkNinePair11 4, combine chunkNinePair12 4⟩ : BookPoly) = partNinePair1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=1) (by decide) rowNinePair1

end BookExtension.Flags
