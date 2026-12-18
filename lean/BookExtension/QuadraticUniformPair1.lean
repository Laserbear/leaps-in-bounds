import BookExtension.QuadraticUniformPair1Part0
import BookExtension.QuadraticUniformPair1Part1
import BookExtension.QuadraticUniformPair1Part2
import BookExtension.QuadraticUniformPair1Part3
import BookExtension.QuadraticUniformPair1Part4
import BookExtension.QuadraticUniformPair1Part5
import BookExtension.QuadraticUniformPair1Part6
import BookExtension.QuadraticUniformPair1Part7
import BookExtension.QuadraticUniformPair1Part8
import BookExtension.QuadraticUniformPair1Part9
import BookExtension.QuadraticUniformPair1Part10
import BookExtension.QuadraticUniformPair1Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partUniformPair1 : BookPoly := ⟨(plus (plus (plus (plus blank pieceUniformPair10_0) pieceUniformPair10_1) pieceUniformPair10_2) pieceUniformPair10_3),
  (plus (plus (plus (plus blank pieceUniformPair11_0) pieceUniformPair11_1) pieceUniformPair11_2) pieceUniformPair11_3),
  (plus (plus (plus (plus blank pieceUniformPair12_0) pieceUniformPair12_1) pieceUniformPair12_2) pieceUniformPair12_3)⟩

theorem paidUniformPair1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partUniformPair1 := by
  have e0 : combine chunkUniformPair10 4 = (plus (plus (plus (plus blank pieceUniformPair10_0) pieceUniformPair10_1) pieceUniformPair10_2) pieceUniformPair10_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformPair10) eqUniformPair10_0) eqUniformPair10_1) eqUniformPair10_2) eqUniformPair10_3)
  have e1 : combine chunkUniformPair11 4 = (plus (plus (plus (plus blank pieceUniformPair11_0) pieceUniformPair11_1) pieceUniformPair11_2) pieceUniformPair11_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformPair11) eqUniformPair11_0) eqUniformPair11_1) eqUniformPair11_2) eqUniformPair11_3)
  have e2 : combine chunkUniformPair12 4 = (plus (plus (plus (plus blank pieceUniformPair12_0) pieceUniformPair12_1) pieceUniformPair12_2) pieceUniformPair12_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformPair12) eqUniformPair12_0) eqUniformPair12_1) eqUniformPair12_2) eqUniformPair12_3)
  have eq : (⟨combine chunkUniformPair10 4, combine chunkUniformPair11 4, combine chunkUniformPair12 4⟩ : BookPoly) = partUniformPair1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=1) (by decide) rowUniformPair1

end BookExtension.Flags
