import BookExtension.QuadraticHalfLoc3Part0
import BookExtension.QuadraticHalfLoc3Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partHalfLoc3 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc30_0) pieceHalfLoc30_1) pieceHalfLoc30_2) pieceHalfLoc30_3) pieceHalfLoc30_4) pieceHalfLoc30_5) pieceHalfLoc30_6) pieceHalfLoc30_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc31_0) pieceHalfLoc31_1) pieceHalfLoc31_2) pieceHalfLoc31_3) pieceHalfLoc31_4) pieceHalfLoc31_5) pieceHalfLoc31_6) pieceHalfLoc31_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc32_0) pieceHalfLoc32_1) pieceHalfLoc32_2) pieceHalfLoc32_3) pieceHalfLoc32_4) pieceHalfLoc32_5) pieceHalfLoc32_6) pieceHalfLoc32_7)⟩

theorem paidHalfLoc3 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partHalfLoc3 := by
  have e0 : combine chunkHalfLoc30 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc30_0) pieceHalfLoc30_1) pieceHalfLoc30_2) pieceHalfLoc30_3) pieceHalfLoc30_4) pieceHalfLoc30_5) pieceHalfLoc30_6) pieceHalfLoc30_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc30) eqHalfLoc30_0) eqHalfLoc30_1) eqHalfLoc30_2) eqHalfLoc30_3) eqHalfLoc30_4) eqHalfLoc30_5) eqHalfLoc30_6) eqHalfLoc30_7)
  have e1 : combine chunkHalfLoc31 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc31_0) pieceHalfLoc31_1) pieceHalfLoc31_2) pieceHalfLoc31_3) pieceHalfLoc31_4) pieceHalfLoc31_5) pieceHalfLoc31_6) pieceHalfLoc31_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc31) eqHalfLoc31_0) eqHalfLoc31_1) eqHalfLoc31_2) eqHalfLoc31_3) eqHalfLoc31_4) eqHalfLoc31_5) eqHalfLoc31_6) eqHalfLoc31_7)
  have e2 : combine chunkHalfLoc32 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc32_0) pieceHalfLoc32_1) pieceHalfLoc32_2) pieceHalfLoc32_3) pieceHalfLoc32_4) pieceHalfLoc32_5) pieceHalfLoc32_6) pieceHalfLoc32_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc32) eqHalfLoc32_0) eqHalfLoc32_1) eqHalfLoc32_2) eqHalfLoc32_3) eqHalfLoc32_4) eqHalfLoc32_5) eqHalfLoc32_6) eqHalfLoc32_7)
  have eq : (⟨combine chunkHalfLoc30 8, combine chunkHalfLoc31 8, combine chunkHalfLoc32 8⟩ : BookPoly) = partHalfLoc3 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=3) (by decide) (l:=rowHalfLoc3) (by decide)

end BookExtension.Flags
