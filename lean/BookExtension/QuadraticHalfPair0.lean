import BookExtension.QuadraticHalfPair0Part0
import BookExtension.QuadraticHalfPair0Part1
import BookExtension.QuadraticHalfPair0Part2
import BookExtension.QuadraticHalfPair0Part3
import BookExtension.QuadraticHalfPair0Part4
import BookExtension.QuadraticHalfPair0Part5
import BookExtension.QuadraticHalfPair0Part6
import BookExtension.QuadraticHalfPair0Part7
import BookExtension.QuadraticHalfPair0Part8
import BookExtension.QuadraticHalfPair0Part9
import BookExtension.QuadraticHalfPair0Part10
import BookExtension.QuadraticHalfPair0Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partHalfPair0 : BookPoly := ⟨(plus (plus (plus (plus blank pieceHalfPair00_0) pieceHalfPair00_1) pieceHalfPair00_2) pieceHalfPair00_3),
  (plus (plus (plus (plus blank pieceHalfPair01_0) pieceHalfPair01_1) pieceHalfPair01_2) pieceHalfPair01_3),
  (plus (plus (plus (plus blank pieceHalfPair02_0) pieceHalfPair02_1) pieceHalfPair02_2) pieceHalfPair02_3)⟩

theorem paidHalfPair0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partHalfPair0 := by
  have e0 : combine chunkHalfPair00 4 = (plus (plus (plus (plus blank pieceHalfPair00_0) pieceHalfPair00_1) pieceHalfPair00_2) pieceHalfPair00_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfPair00) eqHalfPair00_0) eqHalfPair00_1) eqHalfPair00_2) eqHalfPair00_3)
  have e1 : combine chunkHalfPair01 4 = (plus (plus (plus (plus blank pieceHalfPair01_0) pieceHalfPair01_1) pieceHalfPair01_2) pieceHalfPair01_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfPair01) eqHalfPair01_0) eqHalfPair01_1) eqHalfPair01_2) eqHalfPair01_3)
  have e2 : combine chunkHalfPair02 4 = (plus (plus (plus (plus blank pieceHalfPair02_0) pieceHalfPair02_1) pieceHalfPair02_2) pieceHalfPair02_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfPair02) eqHalfPair02_0) eqHalfPair02_1) eqHalfPair02_2) eqHalfPair02_3)
  have eq : (⟨combine chunkHalfPair00 4, combine chunkHalfPair01 4, combine chunkHalfPair02 4⟩ : BookPoly) = partHalfPair0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=0) (by decide) rowHalfPair0

end BookExtension.Flags
