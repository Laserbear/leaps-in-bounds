import BookExtension.QuadraticNineLoc1Part0
import BookExtension.QuadraticNineLoc1Part1
import BookExtension.QuadraticNineLoc1Part2
import BookExtension.QuadraticNineLoc1Part3

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partNineLoc1 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc10_0) pieceNineLoc10_1) pieceNineLoc10_2) pieceNineLoc10_3) pieceNineLoc10_4) pieceNineLoc10_5) pieceNineLoc10_6) pieceNineLoc10_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc11_0) pieceNineLoc11_1) pieceNineLoc11_2) pieceNineLoc11_3) pieceNineLoc11_4) pieceNineLoc11_5) pieceNineLoc11_6) pieceNineLoc11_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc12_0) pieceNineLoc12_1) pieceNineLoc12_2) pieceNineLoc12_3) pieceNineLoc12_4) pieceNineLoc12_5) pieceNineLoc12_6) pieceNineLoc12_7)⟩

theorem paidNineLoc1 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partNineLoc1 := by
  have e0 : combine chunkNineLoc10 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc10_0) pieceNineLoc10_1) pieceNineLoc10_2) pieceNineLoc10_3) pieceNineLoc10_4) pieceNineLoc10_5) pieceNineLoc10_6) pieceNineLoc10_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc10) eqNineLoc10_0) eqNineLoc10_1) eqNineLoc10_2) eqNineLoc10_3) eqNineLoc10_4) eqNineLoc10_5) eqNineLoc10_6) eqNineLoc10_7)
  have e1 : combine chunkNineLoc11 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc11_0) pieceNineLoc11_1) pieceNineLoc11_2) pieceNineLoc11_3) pieceNineLoc11_4) pieceNineLoc11_5) pieceNineLoc11_6) pieceNineLoc11_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc11) eqNineLoc11_0) eqNineLoc11_1) eqNineLoc11_2) eqNineLoc11_3) eqNineLoc11_4) eqNineLoc11_5) eqNineLoc11_6) eqNineLoc11_7)
  have e2 : combine chunkNineLoc12 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc12_0) pieceNineLoc12_1) pieceNineLoc12_2) pieceNineLoc12_3) pieceNineLoc12_4) pieceNineLoc12_5) pieceNineLoc12_6) pieceNineLoc12_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc12) eqNineLoc12_0) eqNineLoc12_1) eqNineLoc12_2) eqNineLoc12_3) eqNineLoc12_4) eqNineLoc12_5) eqNineLoc12_6) eqNineLoc12_7)
  have eq : (⟨combine chunkNineLoc10 8, combine chunkNineLoc11 8, combine chunkNineLoc12 8⟩ : BookPoly) = partNineLoc1 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=1) (by decide) (l:=rowNineLoc1) (by decide)

end BookExtension.Flags
