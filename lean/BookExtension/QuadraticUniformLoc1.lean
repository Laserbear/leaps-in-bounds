import BookExtension.QuadraticUniformLoc1Part0
import BookExtension.QuadraticUniformLoc1Part1
import BookExtension.QuadraticUniformLoc1Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partUniformLoc1 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc10_0) pieceUniformLoc10_1) pieceUniformLoc10_2) pieceUniformLoc10_3) pieceUniformLoc10_4) pieceUniformLoc10_5) pieceUniformLoc10_6) pieceUniformLoc10_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc11_0) pieceUniformLoc11_1) pieceUniformLoc11_2) pieceUniformLoc11_3) pieceUniformLoc11_4) pieceUniformLoc11_5) pieceUniformLoc11_6) pieceUniformLoc11_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc12_0) pieceUniformLoc12_1) pieceUniformLoc12_2) pieceUniformLoc12_3) pieceUniformLoc12_4) pieceUniformLoc12_5) pieceUniformLoc12_6) pieceUniformLoc12_7)⟩

theorem paidUniformLoc1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partUniformLoc1 := by
  have e0 : combine chunkUniformLoc10 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc10_0) pieceUniformLoc10_1) pieceUniformLoc10_2) pieceUniformLoc10_3) pieceUniformLoc10_4) pieceUniformLoc10_5) pieceUniformLoc10_6) pieceUniformLoc10_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc10) eqUniformLoc10_0) eqUniformLoc10_1) eqUniformLoc10_2) eqUniformLoc10_3) eqUniformLoc10_4) eqUniformLoc10_5) eqUniformLoc10_6) eqUniformLoc10_7)
  have e1 : combine chunkUniformLoc11 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc11_0) pieceUniformLoc11_1) pieceUniformLoc11_2) pieceUniformLoc11_3) pieceUniformLoc11_4) pieceUniformLoc11_5) pieceUniformLoc11_6) pieceUniformLoc11_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc11) eqUniformLoc11_0) eqUniformLoc11_1) eqUniformLoc11_2) eqUniformLoc11_3) eqUniformLoc11_4) eqUniformLoc11_5) eqUniformLoc11_6) eqUniformLoc11_7)
  have e2 : combine chunkUniformLoc12 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc12_0) pieceUniformLoc12_1) pieceUniformLoc12_2) pieceUniformLoc12_3) pieceUniformLoc12_4) pieceUniformLoc12_5) pieceUniformLoc12_6) pieceUniformLoc12_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc12) eqUniformLoc12_0) eqUniformLoc12_1) eqUniformLoc12_2) eqUniformLoc12_3) eqUniformLoc12_4) eqUniformLoc12_5) eqUniformLoc12_6) eqUniformLoc12_7)
  have eq : (⟨combine chunkUniformLoc10 8, combine chunkUniformLoc11 8, combine chunkUniformLoc12 8⟩ : BookPoly) = partUniformLoc1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=1) (by decide) (l:=rowUniformLoc1) (by decide)

end BookExtension.Flags
