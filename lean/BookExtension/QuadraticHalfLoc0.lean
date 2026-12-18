import BookExtension.QuadraticHalfLoc0Part0
import BookExtension.QuadraticHalfLoc0Part1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def partHalfLoc0 : BookPoly := ⟨(plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc00_0) pieceHalfLoc00_1) pieceHalfLoc00_2) pieceHalfLoc00_3) pieceHalfLoc00_4) pieceHalfLoc00_5) pieceHalfLoc00_6) pieceHalfLoc00_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc01_0) pieceHalfLoc01_1) pieceHalfLoc01_2) pieceHalfLoc01_3) pieceHalfLoc01_4) pieceHalfLoc01_5) pieceHalfLoc01_6) pieceHalfLoc01_7),
  (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc02_0) pieceHalfLoc02_1) pieceHalfLoc02_2) pieceHalfLoc02_3) pieceHalfLoc02_4) pieceHalfLoc02_5) pieceHalfLoc02_6) pieceHalfLoc02_7)⟩

theorem paidHalfLoc0 {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) :
    ValidPoly (freq A 6 S5_6) u v partHalfLoc0 := by
  have e0 : combine chunkHalfLoc00 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc00_0) pieceHalfLoc00_1) pieceHalfLoc00_2) pieceHalfLoc00_3) pieceHalfLoc00_4) pieceHalfLoc00_5) pieceHalfLoc00_6) pieceHalfLoc00_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc00) eqHalfLoc00_0) eqHalfLoc00_1) eqHalfLoc00_2) eqHalfLoc00_3) eqHalfLoc00_4) eqHalfLoc00_5) eqHalfLoc00_6) eqHalfLoc00_7)
  have e1 : combine chunkHalfLoc01 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc01_0) pieceHalfLoc01_1) pieceHalfLoc01_2) pieceHalfLoc01_3) pieceHalfLoc01_4) pieceHalfLoc01_5) pieceHalfLoc01_6) pieceHalfLoc01_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc01) eqHalfLoc01_0) eqHalfLoc01_1) eqHalfLoc01_2) eqHalfLoc01_3) eqHalfLoc01_4) eqHalfLoc01_5) eqHalfLoc01_6) eqHalfLoc01_7)
  have e2 : combine chunkHalfLoc02 8 = (plus (plus (plus (plus (plus (plus (plus (plus blank pieceHalfLoc02_0) pieceHalfLoc02_1) pieceHalfLoc02_2) pieceHalfLoc02_3) pieceHalfLoc02_4) pieceHalfLoc02_5) pieceHalfLoc02_6) pieceHalfLoc02_7) := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkHalfLoc02) eqHalfLoc02_0) eqHalfLoc02_1) eqHalfLoc02_2) eqHalfLoc02_3) eqHalfLoc02_4) eqHalfLoc02_5) eqHalfLoc02_6) eqHalfLoc02_7)
  have eq : (⟨combine chunkHalfLoc00 8, combine chunkHalfLoc01 8, combine chunkHalfLoc02 8⟩ : BookPoly) = partHalfLoc0 := by
    rw [e0,e1,e2]
    rfl
  rw [←eq]
  exact loc_along h q (by decide) (by omega) V5_3 V5_4 V5_5 (i:=0) (by decide) (l:=rowHalfLoc0) (by decide)

end BookExtension.Flags
