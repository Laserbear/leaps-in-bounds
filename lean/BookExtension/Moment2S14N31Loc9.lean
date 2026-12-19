import BookExtension.Moment2S14N31Loc9Part0
import BookExtension.Moment2S14N31Loc9Part1
import BookExtension.Moment2S14N31Loc9Part2
import BookExtension.Moment2S14N31Loc9Part3
import BookExtension.Moment2S14N31Loc9Part4
import BookExtension.Moment2S14N31Loc9Part5

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc9 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc9_0) pieceM2S14N31Loc9_1) pieceM2S14N31Loc9_2) pieceM2S14N31Loc9_3) pieceM2S14N31Loc9_4) pieceM2S14N31Loc9_5) pieceM2S14N31Loc9_6) pieceM2S14N31Loc9_7) pieceM2S14N31Loc9_8) pieceM2S14N31Loc9_9) pieceM2S14N31Loc9_10) pieceM2S14N31Loc9_11) pieceM2S14N31Loc9_12) pieceM2S14N31Loc9_13) pieceM2S14N31Loc9_14) pieceM2S14N31Loc9_15) pieceM2S14N31Loc9_16) pieceM2S14N31Loc9_17) pieceM2S14N31Loc9_18) pieceM2S14N31Loc9_19) pieceM2S14N31Loc9_20) pieceM2S14N31Loc9_21) pieceM2S14N31Loc9_22) pieceM2S14N31Loc9_23) pieceM2S14N31Loc9_24) pieceM2S14N31Loc9_25) pieceM2S14N31Loc9_26) pieceM2S14N31Loc9_27) pieceM2S14N31Loc9_28) pieceM2S14N31Loc9_29) pieceM2S14N31Loc9_30) pieceM2S14N31Loc9_31)

theorem paidM2S14N31Loc9 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc9 := by
  have eq : combine chunkM2S14N31Loc9 32 = allM2S14N31Loc9 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc9) eqM2S14N31Loc9_0) eqM2S14N31Loc9_1) eqM2S14N31Loc9_2) eqM2S14N31Loc9_3) eqM2S14N31Loc9_4) eqM2S14N31Loc9_5) eqM2S14N31Loc9_6) eqM2S14N31Loc9_7) eqM2S14N31Loc9_8) eqM2S14N31Loc9_9) eqM2S14N31Loc9_10) eqM2S14N31Loc9_11) eqM2S14N31Loc9_12) eqM2S14N31Loc9_13) eqM2S14N31Loc9_14) eqM2S14N31Loc9_15) eqM2S14N31Loc9_16) eqM2S14N31Loc9_17) eqM2S14N31Loc9_18) eqM2S14N31Loc9_19) eqM2S14N31Loc9_20) eqM2S14N31Loc9_21) eqM2S14N31Loc9_22) eqM2S14N31Loc9_23) eqM2S14N31Loc9_24) eqM2S14N31Loc9_25) eqM2S14N31Loc9_26) eqM2S14N31Loc9_27) eqM2S14N31Loc9_28) eqM2S14N31Loc9_29) eqM2S14N31Loc9_30) eqM2S14N31Loc9_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=9) (by decide) (l:=rowM2S14N31Loc9) (by decide)

end BookExtension.Flags
