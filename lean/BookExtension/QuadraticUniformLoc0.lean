import BookExtension.QuadraticUniformLoc0Part0
import BookExtension.QuadraticUniformLoc0Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partUniformLoc0 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc00_0) pieceUniformLoc00_1) pieceUniformLoc00_2) pieceUniformLoc00_3) pieceUniformLoc00_4) pieceUniformLoc00_5) pieceUniformLoc00_6) pieceUniformLoc00_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc01_0) pieceUniformLoc01_1) pieceUniformLoc01_2) pieceUniformLoc01_3) pieceUniformLoc01_4) pieceUniformLoc01_5) pieceUniformLoc01_6) pieceUniformLoc01_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc02_0) pieceUniformLoc02_1) pieceUniformLoc02_2) pieceUniformLoc02_3) pieceUniformLoc02_4) pieceUniformLoc02_5) pieceUniformLoc02_6) pieceUniformLoc02_7)⟩

theorem paidUniformLoc0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partUniformLoc0 := by
  have e0 : combine chunkUniformLoc00 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc00_0) pieceUniformLoc00_1) pieceUniformLoc00_2) pieceUniformLoc00_3) pieceUniformLoc00_4) pieceUniformLoc00_5) pieceUniformLoc00_6) pieceUniformLoc00_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc00) eqUniformLoc00_0) eqUniformLoc00_1) eqUniformLoc00_2) eqUniformLoc00_3) eqUniformLoc00_4) eqUniformLoc00_5) eqUniformLoc00_6) eqUniformLoc00_7)
  have e1 : combine chunkUniformLoc01 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc01_0) pieceUniformLoc01_1) pieceUniformLoc01_2) pieceUniformLoc01_3) pieceUniformLoc01_4) pieceUniformLoc01_5) pieceUniformLoc01_6) pieceUniformLoc01_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc01) eqUniformLoc01_0) eqUniformLoc01_1) eqUniformLoc01_2) eqUniformLoc01_3) eqUniformLoc01_4) eqUniformLoc01_5) eqUniformLoc01_6) eqUniformLoc01_7)
  have e2 : combine chunkUniformLoc02 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceUniformLoc02_0) pieceUniformLoc02_1) pieceUniformLoc02_2) pieceUniformLoc02_3) pieceUniformLoc02_4) pieceUniformLoc02_5) pieceUniformLoc02_6) pieceUniformLoc02_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkUniformLoc02) eqUniformLoc02_0) eqUniformLoc02_1) eqUniformLoc02_2) eqUniformLoc02_3) eqUniformLoc02_4) eqUniformLoc02_5) eqUniformLoc02_6) eqUniformLoc02_7)
  have eq : (⟨combine chunkUniformLoc00 8, combine chunkUniformLoc01 8, combine chunkUniformLoc02 8⟩ : BookPoly) = partUniformLoc0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=0) (by decide) (l:=rowUniformLoc0) (by decide)

end BookExtension.Flags
