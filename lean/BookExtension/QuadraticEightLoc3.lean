import BookExtension.QuadraticEightLoc3Part0
import BookExtension.QuadraticEightLoc3Part1
import BookExtension.QuadraticEightLoc3Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partEightLoc3 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc30_0) pieceEightLoc30_1) pieceEightLoc30_2) pieceEightLoc30_3) pieceEightLoc30_4) pieceEightLoc30_5) pieceEightLoc30_6) pieceEightLoc30_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc31_0) pieceEightLoc31_1) pieceEightLoc31_2) pieceEightLoc31_3) pieceEightLoc31_4) pieceEightLoc31_5) pieceEightLoc31_6) pieceEightLoc31_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc32_0) pieceEightLoc32_1) pieceEightLoc32_2) pieceEightLoc32_3) pieceEightLoc32_4) pieceEightLoc32_5) pieceEightLoc32_6) pieceEightLoc32_7)⟩

theorem paidEightLoc3 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partEightLoc3 := by
  have e0 : combine chunkEightLoc30 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc30_0) pieceEightLoc30_1) pieceEightLoc30_2) pieceEightLoc30_3) pieceEightLoc30_4) pieceEightLoc30_5) pieceEightLoc30_6) pieceEightLoc30_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc30) eqEightLoc30_0) eqEightLoc30_1) eqEightLoc30_2) eqEightLoc30_3) eqEightLoc30_4) eqEightLoc30_5) eqEightLoc30_6) eqEightLoc30_7)
  have e1 : combine chunkEightLoc31 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc31_0) pieceEightLoc31_1) pieceEightLoc31_2) pieceEightLoc31_3) pieceEightLoc31_4) pieceEightLoc31_5) pieceEightLoc31_6) pieceEightLoc31_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc31) eqEightLoc31_0) eqEightLoc31_1) eqEightLoc31_2) eqEightLoc31_3) eqEightLoc31_4) eqEightLoc31_5) eqEightLoc31_6) eqEightLoc31_7)
  have e2 : combine chunkEightLoc32 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc32_0) pieceEightLoc32_1) pieceEightLoc32_2) pieceEightLoc32_3) pieceEightLoc32_4) pieceEightLoc32_5) pieceEightLoc32_6) pieceEightLoc32_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc32) eqEightLoc32_0) eqEightLoc32_1) eqEightLoc32_2) eqEightLoc32_3) eqEightLoc32_4) eqEightLoc32_5) eqEightLoc32_6) eqEightLoc32_7)
  have eq : (⟨combine chunkEightLoc30 8, combine chunkEightLoc31 8, combine chunkEightLoc32 8⟩ : BookPoly) = partEightLoc3 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=3) (by decide) (l:=rowEightLoc3) (by decide)

end BookExtension.Flags
