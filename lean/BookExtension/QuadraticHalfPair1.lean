import BookExtension.QuadraticHalfPair1Part0
import BookExtension.QuadraticHalfPair1Part1
import BookExtension.QuadraticHalfPair1Part2
import BookExtension.QuadraticHalfPair1Part3
import BookExtension.QuadraticHalfPair1Part4
import BookExtension.QuadraticHalfPair1Part5
import BookExtension.QuadraticHalfPair1Part6
import BookExtension.QuadraticHalfPair1Part7
import BookExtension.QuadraticHalfPair1Part8
import BookExtension.QuadraticHalfPair1Part9
import BookExtension.QuadraticHalfPair1Part10
import BookExtension.QuadraticHalfPair1Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partHalfPair1 : BookPoly := ⟨(plus (plus (plus (plus blank pieceHalfPair10_0) pieceHalfPair10_1) pieceHalfPair10_2) pieceHalfPair10_3),
  (plus (plus (plus (plus blank pieceHalfPair11_0) pieceHalfPair11_1) pieceHalfPair11_2) pieceHalfPair11_3),
  (plus (plus (plus (plus blank pieceHalfPair12_0) pieceHalfPair12_1) pieceHalfPair12_2) pieceHalfPair12_3)⟩

theorem paidHalfPair1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partHalfPair1 := by
  have e0 : combine chunkHalfPair10 4 = (plus (plus (plus (plus blank pieceHalfPair10_0) pieceHalfPair10_1) pieceHalfPair10_2) pieceHalfPair10_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfPair10) eqHalfPair10_0) eqHalfPair10_1) eqHalfPair10_2) eqHalfPair10_3)
  have e1 : combine chunkHalfPair11 4 = (plus (plus (plus (plus blank pieceHalfPair11_0) pieceHalfPair11_1) pieceHalfPair11_2) pieceHalfPair11_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfPair11) eqHalfPair11_0) eqHalfPair11_1) eqHalfPair11_2) eqHalfPair11_3)
  have e2 : combine chunkHalfPair12 4 = (plus (plus (plus (plus blank pieceHalfPair12_0) pieceHalfPair12_1) pieceHalfPair12_2) pieceHalfPair12_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfPair12) eqHalfPair12_0) eqHalfPair12_1) eqHalfPair12_2) eqHalfPair12_3)
  have eq : (⟨combine chunkHalfPair10 4, combine chunkHalfPair11 4, combine chunkHalfPair12 4⟩ : BookPoly) = partHalfPair1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=1) (by decide) rowHalfPair1

end BookExtension.Flags
