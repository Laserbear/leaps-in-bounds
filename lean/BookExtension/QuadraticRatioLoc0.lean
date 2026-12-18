import BookExtension.QuadraticRatioLoc0Part0
import BookExtension.QuadraticRatioLoc0Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partRatioLoc0 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc00_0) pieceRatioLoc00_1) pieceRatioLoc00_2) pieceRatioLoc00_3) pieceRatioLoc00_4) pieceRatioLoc00_5) pieceRatioLoc00_6) pieceRatioLoc00_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc01_0) pieceRatioLoc01_1) pieceRatioLoc01_2) pieceRatioLoc01_3) pieceRatioLoc01_4) pieceRatioLoc01_5) pieceRatioLoc01_6) pieceRatioLoc01_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc02_0) pieceRatioLoc02_1) pieceRatioLoc02_2) pieceRatioLoc02_3) pieceRatioLoc02_4) pieceRatioLoc02_5) pieceRatioLoc02_6) pieceRatioLoc02_7)⟩

theorem paidRatioLoc0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partRatioLoc0 := by
  have e0 : combine chunkRatioLoc00 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc00_0) pieceRatioLoc00_1) pieceRatioLoc00_2) pieceRatioLoc00_3) pieceRatioLoc00_4) pieceRatioLoc00_5) pieceRatioLoc00_6) pieceRatioLoc00_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc00) eqRatioLoc00_0) eqRatioLoc00_1) eqRatioLoc00_2) eqRatioLoc00_3) eqRatioLoc00_4) eqRatioLoc00_5) eqRatioLoc00_6) eqRatioLoc00_7)
  have e1 : combine chunkRatioLoc01 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc01_0) pieceRatioLoc01_1) pieceRatioLoc01_2) pieceRatioLoc01_3) pieceRatioLoc01_4) pieceRatioLoc01_5) pieceRatioLoc01_6) pieceRatioLoc01_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc01) eqRatioLoc01_0) eqRatioLoc01_1) eqRatioLoc01_2) eqRatioLoc01_3) eqRatioLoc01_4) eqRatioLoc01_5) eqRatioLoc01_6) eqRatioLoc01_7)
  have e2 : combine chunkRatioLoc02 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc02_0) pieceRatioLoc02_1) pieceRatioLoc02_2) pieceRatioLoc02_3) pieceRatioLoc02_4) pieceRatioLoc02_5) pieceRatioLoc02_6) pieceRatioLoc02_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc02) eqRatioLoc02_0) eqRatioLoc02_1) eqRatioLoc02_2) eqRatioLoc02_3) eqRatioLoc02_4) eqRatioLoc02_5) eqRatioLoc02_6) eqRatioLoc02_7)
  have eq : (⟨combine chunkRatioLoc00 8, combine chunkRatioLoc01 8, combine chunkRatioLoc02 8⟩ : BookPoly) = partRatioLoc0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=0) (by decide) (l:=rowRatioLoc0) (by decide)

end BookExtension.Flags
