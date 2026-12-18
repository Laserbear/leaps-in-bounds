import BookExtension.QuadraticHalfLoc1Part0
import BookExtension.QuadraticHalfLoc1Part1
import BookExtension.QuadraticHalfLoc1Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partHalfLoc1 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc10_0) pieceHalfLoc10_1) pieceHalfLoc10_2) pieceHalfLoc10_3) pieceHalfLoc10_4) pieceHalfLoc10_5) pieceHalfLoc10_6) pieceHalfLoc10_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc11_0) pieceHalfLoc11_1) pieceHalfLoc11_2) pieceHalfLoc11_3) pieceHalfLoc11_4) pieceHalfLoc11_5) pieceHalfLoc11_6) pieceHalfLoc11_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc12_0) pieceHalfLoc12_1) pieceHalfLoc12_2) pieceHalfLoc12_3) pieceHalfLoc12_4) pieceHalfLoc12_5) pieceHalfLoc12_6) pieceHalfLoc12_7)⟩

theorem paidHalfLoc1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partHalfLoc1 := by
  have e0 : combine chunkHalfLoc10 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc10_0) pieceHalfLoc10_1) pieceHalfLoc10_2) pieceHalfLoc10_3) pieceHalfLoc10_4) pieceHalfLoc10_5) pieceHalfLoc10_6) pieceHalfLoc10_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc10) eqHalfLoc10_0) eqHalfLoc10_1) eqHalfLoc10_2) eqHalfLoc10_3) eqHalfLoc10_4) eqHalfLoc10_5) eqHalfLoc10_6) eqHalfLoc10_7)
  have e1 : combine chunkHalfLoc11 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc11_0) pieceHalfLoc11_1) pieceHalfLoc11_2) pieceHalfLoc11_3) pieceHalfLoc11_4) pieceHalfLoc11_5) pieceHalfLoc11_6) pieceHalfLoc11_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc11) eqHalfLoc11_0) eqHalfLoc11_1) eqHalfLoc11_2) eqHalfLoc11_3) eqHalfLoc11_4) eqHalfLoc11_5) eqHalfLoc11_6) eqHalfLoc11_7)
  have e2 : combine chunkHalfLoc12 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc12_0) pieceHalfLoc12_1) pieceHalfLoc12_2) pieceHalfLoc12_3) pieceHalfLoc12_4) pieceHalfLoc12_5) pieceHalfLoc12_6) pieceHalfLoc12_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc12) eqHalfLoc12_0) eqHalfLoc12_1) eqHalfLoc12_2) eqHalfLoc12_3) eqHalfLoc12_4) eqHalfLoc12_5) eqHalfLoc12_6) eqHalfLoc12_7)
  have eq : (⟨combine chunkHalfLoc10 8, combine chunkHalfLoc11 8, combine chunkHalfLoc12 8⟩ : BookPoly) = partHalfLoc1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=1) (by decide) (l:=rowHalfLoc1) (by decide)

end BookExtension.Flags
