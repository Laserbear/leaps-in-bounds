import BookExtension.Moment2S14N31Loc0Part0
import BookExtension.Moment2S14N31Loc0Part1
import BookExtension.Moment2S14N31Loc0Part2
import BookExtension.Moment2S14N31Loc0Part3
import BookExtension.Moment2S14N31Loc0Part4
import BookExtension.Moment2S14N31Loc0Part5
import BookExtension.Moment2S14N31Loc0Part6
import BookExtension.Moment2S14N31Loc0Part7
import BookExtension.Moment2S14N31Loc0Part8
import BookExtension.Moment2S14N31Loc0Part9
import BookExtension.Moment2S14N31Loc0Part10
import BookExtension.Moment2S14N31Loc0Part11
import BookExtension.Moment2S14N31Loc0Part12
import BookExtension.Moment2S14N31Loc0Part13
import BookExtension.Moment2S14N31Loc0Part14
import BookExtension.Moment2S14N31Loc0Part15

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc0 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc0_0) pieceM2S14N31Loc0_1) pieceM2S14N31Loc0_2) pieceM2S14N31Loc0_3) pieceM2S14N31Loc0_4) pieceM2S14N31Loc0_5) pieceM2S14N31Loc0_6) pieceM2S14N31Loc0_7) pieceM2S14N31Loc0_8) pieceM2S14N31Loc0_9) pieceM2S14N31Loc0_10) pieceM2S14N31Loc0_11) pieceM2S14N31Loc0_12) pieceM2S14N31Loc0_13) pieceM2S14N31Loc0_14) pieceM2S14N31Loc0_15) pieceM2S14N31Loc0_16) pieceM2S14N31Loc0_17) pieceM2S14N31Loc0_18) pieceM2S14N31Loc0_19) pieceM2S14N31Loc0_20) pieceM2S14N31Loc0_21) pieceM2S14N31Loc0_22) pieceM2S14N31Loc0_23) pieceM2S14N31Loc0_24) pieceM2S14N31Loc0_25) pieceM2S14N31Loc0_26) pieceM2S14N31Loc0_27) pieceM2S14N31Loc0_28) pieceM2S14N31Loc0_29) pieceM2S14N31Loc0_30) pieceM2S14N31Loc0_31)

theorem paidM2S14N31Loc0 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc0 := by
  have eq : combine chunkM2S14N31Loc0 32 = allM2S14N31Loc0 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc0) eqM2S14N31Loc0_0) eqM2S14N31Loc0_1) eqM2S14N31Loc0_2) eqM2S14N31Loc0_3) eqM2S14N31Loc0_4) eqM2S14N31Loc0_5) eqM2S14N31Loc0_6) eqM2S14N31Loc0_7) eqM2S14N31Loc0_8) eqM2S14N31Loc0_9) eqM2S14N31Loc0_10) eqM2S14N31Loc0_11) eqM2S14N31Loc0_12) eqM2S14N31Loc0_13) eqM2S14N31Loc0_14) eqM2S14N31Loc0_15) eqM2S14N31Loc0_16) eqM2S14N31Loc0_17) eqM2S14N31Loc0_18) eqM2S14N31Loc0_19) eqM2S14N31Loc0_20) eqM2S14N31Loc0_21) eqM2S14N31Loc0_22) eqM2S14N31Loc0_23) eqM2S14N31Loc0_24) eqM2S14N31Loc0_25) eqM2S14N31Loc0_26) eqM2S14N31Loc0_27) eqM2S14N31Loc0_28) eqM2S14N31Loc0_29) eqM2S14N31Loc0_30) eqM2S14N31Loc0_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=0) (by decide) (l:=rowM2S14N31Loc0) (by decide)

end BookExtension.Flags
