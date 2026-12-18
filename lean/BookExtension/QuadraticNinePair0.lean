import BookExtension.QuadraticNinePair0Part0
import BookExtension.QuadraticNinePair0Part1
import BookExtension.QuadraticNinePair0Part2
import BookExtension.QuadraticNinePair0Part3
import BookExtension.QuadraticNinePair0Part4
import BookExtension.QuadraticNinePair0Part5
import BookExtension.QuadraticNinePair0Part6
import BookExtension.QuadraticNinePair0Part7
import BookExtension.QuadraticNinePair0Part8
import BookExtension.QuadraticNinePair0Part9
import BookExtension.QuadraticNinePair0Part10
import BookExtension.QuadraticNinePair0Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partNinePair0 : BookPoly := ⟨(plus (plus (plus (plus blank pieceNinePair00_0) pieceNinePair00_1) pieceNinePair00_2) pieceNinePair00_3),
  (plus (plus (plus (plus blank pieceNinePair01_0) pieceNinePair01_1) pieceNinePair01_2) pieceNinePair01_3),
  (plus (plus (plus (plus blank pieceNinePair02_0) pieceNinePair02_1) pieceNinePair02_2) pieceNinePair02_3)⟩

theorem paidNinePair0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partNinePair0 := by
  have e0 : combine chunkNinePair00 4 = (plus (plus (plus (plus blank pieceNinePair00_0) pieceNinePair00_1) pieceNinePair00_2) pieceNinePair00_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkNinePair00) eqNinePair00_0) eqNinePair00_1) eqNinePair00_2) eqNinePair00_3)
  have e1 : combine chunkNinePair01 4 = (plus (plus (plus (plus blank pieceNinePair01_0) pieceNinePair01_1) pieceNinePair01_2) pieceNinePair01_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkNinePair01) eqNinePair01_0) eqNinePair01_1) eqNinePair01_2) eqNinePair01_3)
  have e2 : combine chunkNinePair02 4 = (plus (plus (plus (plus blank pieceNinePair02_0) pieceNinePair02_1) pieceNinePair02_2) pieceNinePair02_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkNinePair02) eqNinePair02_0) eqNinePair02_1) eqNinePair02_2) eqNinePair02_3)
  have eq : (⟨combine chunkNinePair00 4, combine chunkNinePair01 4, combine chunkNinePair02 4⟩ : BookPoly) = partNinePair0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=0) (by decide) rowNinePair0

end BookExtension.Flags
