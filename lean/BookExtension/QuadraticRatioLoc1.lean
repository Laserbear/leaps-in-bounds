import BookExtension.QuadraticRatioLoc1Part0
import BookExtension.QuadraticRatioLoc1Part1
import BookExtension.QuadraticRatioLoc1Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partRatioLoc1 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc10_0) pieceRatioLoc10_1) pieceRatioLoc10_2) pieceRatioLoc10_3) pieceRatioLoc10_4) pieceRatioLoc10_5) pieceRatioLoc10_6) pieceRatioLoc10_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc11_0) pieceRatioLoc11_1) pieceRatioLoc11_2) pieceRatioLoc11_3) pieceRatioLoc11_4) pieceRatioLoc11_5) pieceRatioLoc11_6) pieceRatioLoc11_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc12_0) pieceRatioLoc12_1) pieceRatioLoc12_2) pieceRatioLoc12_3) pieceRatioLoc12_4) pieceRatioLoc12_5) pieceRatioLoc12_6) pieceRatioLoc12_7)⟩

theorem paidRatioLoc1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partRatioLoc1 := by
  have e0 : combine chunkRatioLoc10 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc10_0) pieceRatioLoc10_1) pieceRatioLoc10_2) pieceRatioLoc10_3) pieceRatioLoc10_4) pieceRatioLoc10_5) pieceRatioLoc10_6) pieceRatioLoc10_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc10) eqRatioLoc10_0) eqRatioLoc10_1) eqRatioLoc10_2) eqRatioLoc10_3) eqRatioLoc10_4) eqRatioLoc10_5) eqRatioLoc10_6) eqRatioLoc10_7)
  have e1 : combine chunkRatioLoc11 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc11_0) pieceRatioLoc11_1) pieceRatioLoc11_2) pieceRatioLoc11_3) pieceRatioLoc11_4) pieceRatioLoc11_5) pieceRatioLoc11_6) pieceRatioLoc11_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc11) eqRatioLoc11_0) eqRatioLoc11_1) eqRatioLoc11_2) eqRatioLoc11_3) eqRatioLoc11_4) eqRatioLoc11_5) eqRatioLoc11_6) eqRatioLoc11_7)
  have e2 : combine chunkRatioLoc12 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceRatioLoc12_0) pieceRatioLoc12_1) pieceRatioLoc12_2) pieceRatioLoc12_3) pieceRatioLoc12_4) pieceRatioLoc12_5) pieceRatioLoc12_6) pieceRatioLoc12_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkRatioLoc12) eqRatioLoc12_0) eqRatioLoc12_1) eqRatioLoc12_2) eqRatioLoc12_3) eqRatioLoc12_4) eqRatioLoc12_5) eqRatioLoc12_6) eqRatioLoc12_7)
  have eq : (⟨combine chunkRatioLoc10 8, combine chunkRatioLoc11 8, combine chunkRatioLoc12 8⟩ : BookPoly) = partRatioLoc1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=1) (by decide) (l:=rowRatioLoc1) (by decide)

end BookExtension.Flags
