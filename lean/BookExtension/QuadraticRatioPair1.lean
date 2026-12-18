import BookExtension.QuadraticRatioPair1Part0
import BookExtension.QuadraticRatioPair1Part1
import BookExtension.QuadraticRatioPair1Part2
import BookExtension.QuadraticRatioPair1Part3
import BookExtension.QuadraticRatioPair1Part4
import BookExtension.QuadraticRatioPair1Part5
import BookExtension.QuadraticRatioPair1Part6
import BookExtension.QuadraticRatioPair1Part7
import BookExtension.QuadraticRatioPair1Part8
import BookExtension.QuadraticRatioPair1Part9
import BookExtension.QuadraticRatioPair1Part10
import BookExtension.QuadraticRatioPair1Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partRatioPair1 : BookPoly := ⟨(plus (plus (plus (plus blank pieceRatioPair10_0) pieceRatioPair10_1) pieceRatioPair10_2) pieceRatioPair10_3),
  (plus (plus (plus (plus blank pieceRatioPair11_0) pieceRatioPair11_1) pieceRatioPair11_2) pieceRatioPair11_3),
  (plus (plus (plus (plus blank pieceRatioPair12_0) pieceRatioPair12_1) pieceRatioPair12_2) pieceRatioPair12_3)⟩

theorem paidRatioPair1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partRatioPair1 := by
  have e0 : combine chunkRatioPair10 4 = (plus (plus (plus (plus blank pieceRatioPair10_0) pieceRatioPair10_1) pieceRatioPair10_2) pieceRatioPair10_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioPair10) eqRatioPair10_0) eqRatioPair10_1) eqRatioPair10_2) eqRatioPair10_3)
  have e1 : combine chunkRatioPair11 4 = (plus (plus (plus (plus blank pieceRatioPair11_0) pieceRatioPair11_1) pieceRatioPair11_2) pieceRatioPair11_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioPair11) eqRatioPair11_0) eqRatioPair11_1) eqRatioPair11_2) eqRatioPair11_3)
  have e2 : combine chunkRatioPair12 4 = (plus (plus (plus (plus blank pieceRatioPair12_0) pieceRatioPair12_1) pieceRatioPair12_2) pieceRatioPair12_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioPair12) eqRatioPair12_0) eqRatioPair12_1) eqRatioPair12_2) eqRatioPair12_3)
  have eq : (⟨combine chunkRatioPair10 4, combine chunkRatioPair11 4, combine chunkRatioPair12 4⟩ : BookPoly) = partRatioPair1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=1) (by decide) rowRatioPair1

end BookExtension.Flags
