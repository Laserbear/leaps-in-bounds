import BookExtension.QuadraticNineLoc3Part0
import BookExtension.QuadraticNineLoc3Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partNineLoc3 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc30_0) pieceNineLoc30_1) pieceNineLoc30_2) pieceNineLoc30_3) pieceNineLoc30_4) pieceNineLoc30_5) pieceNineLoc30_6) pieceNineLoc30_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc31_0) pieceNineLoc31_1) pieceNineLoc31_2) pieceNineLoc31_3) pieceNineLoc31_4) pieceNineLoc31_5) pieceNineLoc31_6) pieceNineLoc31_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc32_0) pieceNineLoc32_1) pieceNineLoc32_2) pieceNineLoc32_3) pieceNineLoc32_4) pieceNineLoc32_5) pieceNineLoc32_6) pieceNineLoc32_7)⟩

theorem paidNineLoc3 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partNineLoc3 := by
  have e0 : combine chunkNineLoc30 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc30_0) pieceNineLoc30_1) pieceNineLoc30_2) pieceNineLoc30_3) pieceNineLoc30_4) pieceNineLoc30_5) pieceNineLoc30_6) pieceNineLoc30_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc30) eqNineLoc30_0) eqNineLoc30_1) eqNineLoc30_2) eqNineLoc30_3) eqNineLoc30_4) eqNineLoc30_5) eqNineLoc30_6) eqNineLoc30_7)
  have e1 : combine chunkNineLoc31 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc31_0) pieceNineLoc31_1) pieceNineLoc31_2) pieceNineLoc31_3) pieceNineLoc31_4) pieceNineLoc31_5) pieceNineLoc31_6) pieceNineLoc31_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc31) eqNineLoc31_0) eqNineLoc31_1) eqNineLoc31_2) eqNineLoc31_3) eqNineLoc31_4) eqNineLoc31_5) eqNineLoc31_6) eqNineLoc31_7)
  have e2 : combine chunkNineLoc32 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc32_0) pieceNineLoc32_1) pieceNineLoc32_2) pieceNineLoc32_3) pieceNineLoc32_4) pieceNineLoc32_5) pieceNineLoc32_6) pieceNineLoc32_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc32) eqNineLoc32_0) eqNineLoc32_1) eqNineLoc32_2) eqNineLoc32_3) eqNineLoc32_4) eqNineLoc32_5) eqNineLoc32_6) eqNineLoc32_7)
  have eq : (⟨combine chunkNineLoc30 8, combine chunkNineLoc31 8, combine chunkNineLoc32 8⟩ : BookPoly) = partNineLoc3 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=3) (by decide) (l:=rowNineLoc3) (by decide)

end BookExtension.Flags
