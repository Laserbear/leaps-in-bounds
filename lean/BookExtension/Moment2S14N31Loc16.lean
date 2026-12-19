import BookExtension.Moment2S14N31Loc16Part0
import BookExtension.Moment2S14N31Loc16Part1
import BookExtension.Moment2S14N31Loc16Part2
import BookExtension.Moment2S14N31Loc16Part3
import BookExtension.Moment2S14N31Loc16Part4
import BookExtension.Moment2S14N31Loc16Part5
import BookExtension.Moment2S14N31Loc16Part6
import BookExtension.Moment2S14N31Loc16Part7
import BookExtension.Moment2S14N31Loc16Part8
import BookExtension.Moment2S14N31Loc16Part9
import BookExtension.Moment2S14N31Loc16Part10
import BookExtension.Moment2S14N31Loc16Part11
import BookExtension.Moment2S14N31Loc16Part12

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc16 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc16_0) pieceM2S14N31Loc16_1) pieceM2S14N31Loc16_2) pieceM2S14N31Loc16_3) pieceM2S14N31Loc16_4) pieceM2S14N31Loc16_5) pieceM2S14N31Loc16_6) pieceM2S14N31Loc16_7) pieceM2S14N31Loc16_8) pieceM2S14N31Loc16_9) pieceM2S14N31Loc16_10) pieceM2S14N31Loc16_11) pieceM2S14N31Loc16_12) pieceM2S14N31Loc16_13) pieceM2S14N31Loc16_14) pieceM2S14N31Loc16_15) pieceM2S14N31Loc16_16) pieceM2S14N31Loc16_17) pieceM2S14N31Loc16_18) pieceM2S14N31Loc16_19) pieceM2S14N31Loc16_20) pieceM2S14N31Loc16_21) pieceM2S14N31Loc16_22) pieceM2S14N31Loc16_23) pieceM2S14N31Loc16_24) pieceM2S14N31Loc16_25) pieceM2S14N31Loc16_26) pieceM2S14N31Loc16_27) pieceM2S14N31Loc16_28) pieceM2S14N31Loc16_29) pieceM2S14N31Loc16_30) pieceM2S14N31Loc16_31)

theorem paidM2S14N31Loc16 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc16 := by
  have eq : combine chunkM2S14N31Loc16 32 = allM2S14N31Loc16 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc16) eqM2S14N31Loc16_0) eqM2S14N31Loc16_1) eqM2S14N31Loc16_2) eqM2S14N31Loc16_3) eqM2S14N31Loc16_4) eqM2S14N31Loc16_5) eqM2S14N31Loc16_6) eqM2S14N31Loc16_7) eqM2S14N31Loc16_8) eqM2S14N31Loc16_9) eqM2S14N31Loc16_10) eqM2S14N31Loc16_11) eqM2S14N31Loc16_12) eqM2S14N31Loc16_13) eqM2S14N31Loc16_14) eqM2S14N31Loc16_15) eqM2S14N31Loc16_16) eqM2S14N31Loc16_17) eqM2S14N31Loc16_18) eqM2S14N31Loc16_19) eqM2S14N31Loc16_20) eqM2S14N31Loc16_21) eqM2S14N31Loc16_22) eqM2S14N31Loc16_23) eqM2S14N31Loc16_24) eqM2S14N31Loc16_25) eqM2S14N31Loc16_26) eqM2S14N31Loc16_27) eqM2S14N31Loc16_28) eqM2S14N31Loc16_29) eqM2S14N31Loc16_30) eqM2S14N31Loc16_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=16) (by decide) (l:=rowM2S14N31Loc16) (by decide)

end BookExtension.Flags
