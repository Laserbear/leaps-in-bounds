import BookExtension.QuadraticRatioLoc3Part0
import BookExtension.QuadraticRatioLoc3Part1
import BookExtension.QuadraticRatioLoc3Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partRatioLoc3 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc30_0) pieceRatioLoc30_1) pieceRatioLoc30_2) pieceRatioLoc30_3) pieceRatioLoc30_4) pieceRatioLoc30_5) pieceRatioLoc30_6) pieceRatioLoc30_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc31_0) pieceRatioLoc31_1) pieceRatioLoc31_2) pieceRatioLoc31_3) pieceRatioLoc31_4) pieceRatioLoc31_5) pieceRatioLoc31_6) pieceRatioLoc31_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc32_0) pieceRatioLoc32_1) pieceRatioLoc32_2) pieceRatioLoc32_3) pieceRatioLoc32_4) pieceRatioLoc32_5) pieceRatioLoc32_6) pieceRatioLoc32_7)⟩

theorem paidRatioLoc3 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partRatioLoc3 := by
  have e0 : combine chunkRatioLoc30 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc30_0) pieceRatioLoc30_1) pieceRatioLoc30_2) pieceRatioLoc30_3) pieceRatioLoc30_4) pieceRatioLoc30_5) pieceRatioLoc30_6) pieceRatioLoc30_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc30) eqRatioLoc30_0) eqRatioLoc30_1) eqRatioLoc30_2) eqRatioLoc30_3) eqRatioLoc30_4) eqRatioLoc30_5) eqRatioLoc30_6) eqRatioLoc30_7)
  have e1 : combine chunkRatioLoc31 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc31_0) pieceRatioLoc31_1) pieceRatioLoc31_2) pieceRatioLoc31_3) pieceRatioLoc31_4) pieceRatioLoc31_5) pieceRatioLoc31_6) pieceRatioLoc31_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc31) eqRatioLoc31_0) eqRatioLoc31_1) eqRatioLoc31_2) eqRatioLoc31_3) eqRatioLoc31_4) eqRatioLoc31_5) eqRatioLoc31_6) eqRatioLoc31_7)
  have e2 : combine chunkRatioLoc32 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc32_0) pieceRatioLoc32_1) pieceRatioLoc32_2) pieceRatioLoc32_3) pieceRatioLoc32_4) pieceRatioLoc32_5) pieceRatioLoc32_6) pieceRatioLoc32_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc32) eqRatioLoc32_0) eqRatioLoc32_1) eqRatioLoc32_2) eqRatioLoc32_3) eqRatioLoc32_4) eqRatioLoc32_5) eqRatioLoc32_6) eqRatioLoc32_7)
  have eq : (⟨combine chunkRatioLoc30 8, combine chunkRatioLoc31 8, combine chunkRatioLoc32 8⟩ : BookPoly) = partRatioLoc3 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=3) (by decide) (l:=rowRatioLoc3) (by decide)

end BookExtension.Flags
