import BookExtension.QuadraticRatioPair0Part0
import BookExtension.QuadraticRatioPair0Part1
import BookExtension.QuadraticRatioPair0Part2
import BookExtension.QuadraticRatioPair0Part3
import BookExtension.QuadraticRatioPair0Part4
import BookExtension.QuadraticRatioPair0Part5
import BookExtension.QuadraticRatioPair0Part6
import BookExtension.QuadraticRatioPair0Part7
import BookExtension.QuadraticRatioPair0Part8
import BookExtension.QuadraticRatioPair0Part9
import BookExtension.QuadraticRatioPair0Part10
import BookExtension.QuadraticRatioPair0Part11

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partRatioPair0 : BookPoly := ⟨(plus (plus (plus (plus blank pieceRatioPair00_0) pieceRatioPair00_1) pieceRatioPair00_2) pieceRatioPair00_3),
  (plus (plus (plus (plus blank pieceRatioPair01_0) pieceRatioPair01_1) pieceRatioPair01_2) pieceRatioPair01_3),
  (plus (plus (plus (plus blank pieceRatioPair02_0) pieceRatioPair02_1) pieceRatioPair02_2) pieceRatioPair02_3)⟩

theorem paidRatioPair0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partRatioPair0 := by
  have e0 : combine chunkRatioPair00 4 = (plus (plus (plus (plus blank pieceRatioPair00_0) pieceRatioPair00_1) pieceRatioPair00_2) pieceRatioPair00_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioPair00) eqRatioPair00_0) eqRatioPair00_1) eqRatioPair00_2) eqRatioPair00_3)
  have e1 : combine chunkRatioPair01 4 = (plus (plus (plus (plus blank pieceRatioPair01_0) pieceRatioPair01_1) pieceRatioPair01_2) pieceRatioPair01_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioPair01) eqRatioPair01_0) eqRatioPair01_1) eqRatioPair01_2) eqRatioPair01_3)
  have e2 : combine chunkRatioPair02 4 = (plus (plus (plus (plus blank pieceRatioPair02_0) pieceRatioPair02_1) pieceRatioPair02_2) pieceRatioPair02_3) := (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioPair02) eqRatioPair02_0) eqRatioPair02_1) eqRatioPair02_2) eqRatioPair02_3)
  have eq : (⟨combine chunkRatioPair00 4, combine chunkRatioPair01 4, combine chunkRatioPair02 4⟩ : BookPoly) = partRatioPair0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact pair_along h q (by decide) (by omega) V5_2 V5_3 V5_4 V5_5 (i:=0) (by decide) rowRatioPair0

end BookExtension.Flags
