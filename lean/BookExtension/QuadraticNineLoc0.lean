import BookExtension.QuadraticNineLoc0Part0
import BookExtension.QuadraticNineLoc0Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partNineLoc0 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc00_0) pieceNineLoc00_1) pieceNineLoc00_2) pieceNineLoc00_3) pieceNineLoc00_4) pieceNineLoc00_5) pieceNineLoc00_6) pieceNineLoc00_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc01_0) pieceNineLoc01_1) pieceNineLoc01_2) pieceNineLoc01_3) pieceNineLoc01_4) pieceNineLoc01_5) pieceNineLoc01_6) pieceNineLoc01_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc02_0) pieceNineLoc02_1) pieceNineLoc02_2) pieceNineLoc02_3) pieceNineLoc02_4) pieceNineLoc02_5) pieceNineLoc02_6) pieceNineLoc02_7)⟩

theorem paidNineLoc0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partNineLoc0 := by
  have e0 : combine chunkNineLoc00 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc00_0) pieceNineLoc00_1) pieceNineLoc00_2) pieceNineLoc00_3) pieceNineLoc00_4) pieceNineLoc00_5) pieceNineLoc00_6) pieceNineLoc00_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc00) eqNineLoc00_0) eqNineLoc00_1) eqNineLoc00_2) eqNineLoc00_3) eqNineLoc00_4) eqNineLoc00_5) eqNineLoc00_6) eqNineLoc00_7)
  have e1 : combine chunkNineLoc01 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc01_0) pieceNineLoc01_1) pieceNineLoc01_2) pieceNineLoc01_3) pieceNineLoc01_4) pieceNineLoc01_5) pieceNineLoc01_6) pieceNineLoc01_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc01) eqNineLoc01_0) eqNineLoc01_1) eqNineLoc01_2) eqNineLoc01_3) eqNineLoc01_4) eqNineLoc01_5) eqNineLoc01_6) eqNineLoc01_7)
  have e2 : combine chunkNineLoc02 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceNineLoc02_0) pieceNineLoc02_1) pieceNineLoc02_2) pieceNineLoc02_3) pieceNineLoc02_4) pieceNineLoc02_5) pieceNineLoc02_6) pieceNineLoc02_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkNineLoc02) eqNineLoc02_0) eqNineLoc02_1) eqNineLoc02_2) eqNineLoc02_3) eqNineLoc02_4) eqNineLoc02_5) eqNineLoc02_6) eqNineLoc02_7)
  have eq : (⟨combine chunkNineLoc00 8, combine chunkNineLoc01 8, combine chunkNineLoc02 8⟩ : BookPoly) = partNineLoc0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=0) (by decide) (l:=rowNineLoc0) (by decide)

end BookExtension.Flags
