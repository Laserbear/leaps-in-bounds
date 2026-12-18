import BookExtension.QuadraticEightLoc1Part0
import BookExtension.QuadraticEightLoc1Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partEightLoc1 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc10_0) pieceEightLoc10_1) pieceEightLoc10_2) pieceEightLoc10_3) pieceEightLoc10_4) pieceEightLoc10_5) pieceEightLoc10_6) pieceEightLoc10_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc11_0) pieceEightLoc11_1) pieceEightLoc11_2) pieceEightLoc11_3) pieceEightLoc11_4) pieceEightLoc11_5) pieceEightLoc11_6) pieceEightLoc11_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc12_0) pieceEightLoc12_1) pieceEightLoc12_2) pieceEightLoc12_3) pieceEightLoc12_4) pieceEightLoc12_5) pieceEightLoc12_6) pieceEightLoc12_7)⟩

theorem paidEightLoc1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partEightLoc1 := by
  have e0 : combine chunkEightLoc10 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc10_0) pieceEightLoc10_1) pieceEightLoc10_2) pieceEightLoc10_3) pieceEightLoc10_4) pieceEightLoc10_5) pieceEightLoc10_6) pieceEightLoc10_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc10) eqEightLoc10_0) eqEightLoc10_1) eqEightLoc10_2) eqEightLoc10_3) eqEightLoc10_4) eqEightLoc10_5) eqEightLoc10_6) eqEightLoc10_7)
  have e1 : combine chunkEightLoc11 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc11_0) pieceEightLoc11_1) pieceEightLoc11_2) pieceEightLoc11_3) pieceEightLoc11_4) pieceEightLoc11_5) pieceEightLoc11_6) pieceEightLoc11_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc11) eqEightLoc11_0) eqEightLoc11_1) eqEightLoc11_2) eqEightLoc11_3) eqEightLoc11_4) eqEightLoc11_5) eqEightLoc11_6) eqEightLoc11_7)
  have e2 : combine chunkEightLoc12 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceEightLoc12_0) pieceEightLoc12_1) pieceEightLoc12_2) pieceEightLoc12_3) pieceEightLoc12_4) pieceEightLoc12_5) pieceEightLoc12_6) pieceEightLoc12_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkEightLoc12) eqEightLoc12_0) eqEightLoc12_1) eqEightLoc12_2) eqEightLoc12_3) eqEightLoc12_4) eqEightLoc12_5) eqEightLoc12_6) eqEightLoc12_7)
  have eq : (⟨combine chunkEightLoc10 8, combine chunkEightLoc11 8, combine chunkEightLoc12 8⟩ : BookPoly) = partEightLoc1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=1) (by decide) (l:=rowEightLoc1) (by decide)

end BookExtension.Flags
