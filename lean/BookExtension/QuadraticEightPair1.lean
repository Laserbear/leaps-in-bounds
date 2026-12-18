import BookExtension.QuadraticEightPair1Part0
import BookExtension.QuadraticEightPair1Part1
import BookExtension.QuadraticEightPair1Part2
import BookExtension.QuadraticEightPair1Part3
import BookExtension.QuadraticEightPair1Part4
import BookExtension.QuadraticEightPair1Part5
import BookExtension.QuadraticEightPair1Part6
import BookExtension.QuadraticEightPair1Part7
import BookExtension.QuadraticEightPair1Part8
import BookExtension.QuadraticEightPair1Part9
import BookExtension.QuadraticEightPair1Part10
import BookExtension.QuadraticEightPair1Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partEightPair1 : BookPoly := ⟨(plus (plus (plus (plus blank pieceEightPair10_0) pieceEightPair10_1) pieceEightPair10_2) pieceEightPair10_3),
  (plus (plus (plus (plus blank pieceEightPair11_0) pieceEightPair11_1) pieceEightPair11_2) pieceEightPair11_3),
  (plus (plus (plus (plus blank pieceEightPair12_0) pieceEightPair12_1) pieceEightPair12_2) pieceEightPair12_3)⟩

theorem paidEightPair1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partEightPair1 := by
  have e0 : combine chunkEightPair10 4 = (plus (plus (plus (plus blank pieceEightPair10_0) pieceEightPair10_1) pieceEightPair10_2) pieceEightPair10_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkEightPair10) eqEightPair10_0) eqEightPair10_1) eqEightPair10_2) eqEightPair10_3)
  have e1 : combine chunkEightPair11 4 = (plus (plus (plus (plus blank pieceEightPair11_0) pieceEightPair11_1) pieceEightPair11_2) pieceEightPair11_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkEightPair11) eqEightPair11_0) eqEightPair11_1) eqEightPair11_2) eqEightPair11_3)
  have e2 : combine chunkEightPair12 4 = (plus (plus (plus (plus blank pieceEightPair12_0) pieceEightPair12_1) pieceEightPair12_2) pieceEightPair12_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkEightPair12) eqEightPair12_0) eqEightPair12_1) eqEightPair12_2) eqEightPair12_3)
  have eq : (⟨combine chunkEightPair10 4, combine chunkEightPair11 4, combine chunkEightPair12 4⟩ : BookPoly) = partEightPair1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=1) (by decide) rowEightPair1

end BookExtension.Flags
