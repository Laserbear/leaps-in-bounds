import BookExtension.QuadraticUniformLoc3Part0
import BookExtension.QuadraticUniformLoc3Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partUniformLoc3 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc30_0) pieceUniformLoc30_1) pieceUniformLoc30_2) pieceUniformLoc30_3) pieceUniformLoc30_4) pieceUniformLoc30_5) pieceUniformLoc30_6) pieceUniformLoc30_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc31_0) pieceUniformLoc31_1) pieceUniformLoc31_2) pieceUniformLoc31_3) pieceUniformLoc31_4) pieceUniformLoc31_5) pieceUniformLoc31_6) pieceUniformLoc31_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc32_0) pieceUniformLoc32_1) pieceUniformLoc32_2) pieceUniformLoc32_3) pieceUniformLoc32_4) pieceUniformLoc32_5) pieceUniformLoc32_6) pieceUniformLoc32_7)⟩

theorem paidUniformLoc3 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partUniformLoc3 := by
  have e0 : combine chunkUniformLoc30 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc30_0) pieceUniformLoc30_1) pieceUniformLoc30_2) pieceUniformLoc30_3) pieceUniformLoc30_4) pieceUniformLoc30_5) pieceUniformLoc30_6) pieceUniformLoc30_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc30) eqUniformLoc30_0) eqUniformLoc30_1) eqUniformLoc30_2) eqUniformLoc30_3) eqUniformLoc30_4) eqUniformLoc30_5) eqUniformLoc30_6) eqUniformLoc30_7)
  have e1 : combine chunkUniformLoc31 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc31_0) pieceUniformLoc31_1) pieceUniformLoc31_2) pieceUniformLoc31_3) pieceUniformLoc31_4) pieceUniformLoc31_5) pieceUniformLoc31_6) pieceUniformLoc31_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc31) eqUniformLoc31_0) eqUniformLoc31_1) eqUniformLoc31_2) eqUniformLoc31_3) eqUniformLoc31_4) eqUniformLoc31_5) eqUniformLoc31_6) eqUniformLoc31_7)
  have e2 : combine chunkUniformLoc32 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc32_0) pieceUniformLoc32_1) pieceUniformLoc32_2) pieceUniformLoc32_3) pieceUniformLoc32_4) pieceUniformLoc32_5) pieceUniformLoc32_6) pieceUniformLoc32_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc32) eqUniformLoc32_0) eqUniformLoc32_1) eqUniformLoc32_2) eqUniformLoc32_3) eqUniformLoc32_4) eqUniformLoc32_5) eqUniformLoc32_6) eqUniformLoc32_7)
  have eq : (⟨combine chunkUniformLoc30 8, combine chunkUniformLoc31 8, combine chunkUniformLoc32 8⟩ : BookPoly) = partUniformLoc3 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=3) (by decide) (l:=rowUniformLoc3) (by decide)

end BookExtension.Flags
