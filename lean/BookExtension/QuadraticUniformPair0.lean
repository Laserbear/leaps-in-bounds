import BookExtension.QuadraticUniformPair0Part0
import BookExtension.QuadraticUniformPair0Part1
import BookExtension.QuadraticUniformPair0Part2
import BookExtension.QuadraticUniformPair0Part3
import BookExtension.QuadraticUniformPair0Part4
import BookExtension.QuadraticUniformPair0Part5
import BookExtension.QuadraticUniformPair0Part6
import BookExtension.QuadraticUniformPair0Part7
import BookExtension.QuadraticUniformPair0Part8
import BookExtension.QuadraticUniformPair0Part9
import BookExtension.QuadraticUniformPair0Part10
import BookExtension.QuadraticUniformPair0Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partUniformPair0 : BookPoly := ⟨(plus (plus (plus (plus blank pieceUniformPair00_0) pieceUniformPair00_1) pieceUniformPair00_2) pieceUniformPair00_3),
  (plus (plus (plus (plus blank pieceUniformPair01_0) pieceUniformPair01_1) pieceUniformPair01_2) pieceUniformPair01_3),
  (plus (plus (plus (plus blank pieceUniformPair02_0) pieceUniformPair02_1) pieceUniformPair02_2) pieceUniformPair02_3)⟩

theorem paidUniformPair0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partUniformPair0 := by
  have e0 : combine chunkUniformPair00 4 = (plus (plus (plus (plus blank pieceUniformPair00_0) pieceUniformPair00_1) pieceUniformPair00_2) pieceUniformPair00_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformPair00) eqUniformPair00_0) eqUniformPair00_1) eqUniformPair00_2) eqUniformPair00_3)
  have e1 : combine chunkUniformPair01 4 = (plus (plus (plus (plus blank pieceUniformPair01_0) pieceUniformPair01_1) pieceUniformPair01_2) pieceUniformPair01_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformPair01) eqUniformPair01_0) eqUniformPair01_1) eqUniformPair01_2) eqUniformPair01_3)
  have e2 : combine chunkUniformPair02 4 = (plus (plus (plus (plus blank pieceUniformPair02_0) pieceUniformPair02_1) pieceUniformPair02_2) pieceUniformPair02_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformPair02) eqUniformPair02_0) eqUniformPair02_1) eqUniformPair02_2) eqUniformPair02_3)
  have eq : (⟨combine chunkUniformPair00 4, combine chunkUniformPair01 4, combine chunkUniformPair02 4⟩ : BookPoly) = partUniformPair0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=0) (by decide) rowUniformPair0

end BookExtension.Flags
