import BookExtension.QuadraticEightPair0Part0
import BookExtension.QuadraticEightPair0Part1
import BookExtension.QuadraticEightPair0Part2
import BookExtension.QuadraticEightPair0Part3
import BookExtension.QuadraticEightPair0Part4
import BookExtension.QuadraticEightPair0Part5
import BookExtension.QuadraticEightPair0Part6
import BookExtension.QuadraticEightPair0Part7
import BookExtension.QuadraticEightPair0Part8
import BookExtension.QuadraticEightPair0Part9
import BookExtension.QuadraticEightPair0Part10
import BookExtension.QuadraticEightPair0Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partEightPair0 : BookPoly := ⟨(plus (plus (plus (plus blank pieceEightPair00_0) pieceEightPair00_1) pieceEightPair00_2) pieceEightPair00_3),
  (plus (plus (plus (plus blank pieceEightPair01_0) pieceEightPair01_1) pieceEightPair01_2) pieceEightPair01_3),
  (plus (plus (plus (plus blank pieceEightPair02_0) pieceEightPair02_1) pieceEightPair02_2) pieceEightPair02_3)⟩

theorem paidEightPair0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partEightPair0 := by
  have e0 : combine chunkEightPair00 4 = (plus (plus (plus (plus blank pieceEightPair00_0) pieceEightPair00_1) pieceEightPair00_2) pieceEightPair00_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkEightPair00) eqEightPair00_0) eqEightPair00_1) eqEightPair00_2) eqEightPair00_3)
  have e1 : combine chunkEightPair01 4 = (plus (plus (plus (plus blank pieceEightPair01_0) pieceEightPair01_1) pieceEightPair01_2) pieceEightPair01_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkEightPair01) eqEightPair01_0) eqEightPair01_1) eqEightPair01_2) eqEightPair01_3)
  have e2 : combine chunkEightPair02 4 = (plus (plus (plus (plus blank pieceEightPair02_0) pieceEightPair02_1) pieceEightPair02_2) pieceEightPair02_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkEightPair02) eqEightPair02_0) eqEightPair02_1) eqEightPair02_2) eqEightPair02_3)
  have eq : (⟨combine chunkEightPair00 4, combine chunkEightPair01 4, combine chunkEightPair02 4⟩ : BookPoly) = partEightPair0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=0) (by decide) rowEightPair0

end BookExtension.Flags
