import BookExtension.Moment2S14N31Loc3Part0
import BookExtension.Moment2S14N31Loc3Part1
import BookExtension.Moment2S14N31Loc3Part2
import BookExtension.Moment2S14N31Loc3Part3
import BookExtension.Moment2S14N31Loc3Part4
import BookExtension.Moment2S14N31Loc3Part5
import BookExtension.Moment2S14N31Loc3Part6
import BookExtension.Moment2S14N31Loc3Part7
import BookExtension.Moment2S14N31Loc3Part8
import BookExtension.Moment2S14N31Loc3Part9
import BookExtension.Moment2S14N31Loc3Part10
import BookExtension.Moment2S14N31Loc3Part11
import BookExtension.Moment2S14N31Loc3Part12
import BookExtension.Moment2S14N31Loc3Part13

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc3 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc3_0) pieceM2S14N31Loc3_1) pieceM2S14N31Loc3_2) pieceM2S14N31Loc3_3) pieceM2S14N31Loc3_4) pieceM2S14N31Loc3_5) pieceM2S14N31Loc3_6) pieceM2S14N31Loc3_7) pieceM2S14N31Loc3_8) pieceM2S14N31Loc3_9) pieceM2S14N31Loc3_10) pieceM2S14N31Loc3_11) pieceM2S14N31Loc3_12) pieceM2S14N31Loc3_13) pieceM2S14N31Loc3_14) pieceM2S14N31Loc3_15) pieceM2S14N31Loc3_16) pieceM2S14N31Loc3_17) pieceM2S14N31Loc3_18) pieceM2S14N31Loc3_19) pieceM2S14N31Loc3_20) pieceM2S14N31Loc3_21) pieceM2S14N31Loc3_22) pieceM2S14N31Loc3_23) pieceM2S14N31Loc3_24) pieceM2S14N31Loc3_25) pieceM2S14N31Loc3_26) pieceM2S14N31Loc3_27) pieceM2S14N31Loc3_28) pieceM2S14N31Loc3_29) pieceM2S14N31Loc3_30) pieceM2S14N31Loc3_31)

theorem paidM2S14N31Loc3 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc3 := by
  have eq : combine chunkM2S14N31Loc3 32 = allM2S14N31Loc3 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc3) eqM2S14N31Loc3_0) eqM2S14N31Loc3_1) eqM2S14N31Loc3_2) eqM2S14N31Loc3_3) eqM2S14N31Loc3_4) eqM2S14N31Loc3_5) eqM2S14N31Loc3_6) eqM2S14N31Loc3_7) eqM2S14N31Loc3_8) eqM2S14N31Loc3_9) eqM2S14N31Loc3_10) eqM2S14N31Loc3_11) eqM2S14N31Loc3_12) eqM2S14N31Loc3_13) eqM2S14N31Loc3_14) eqM2S14N31Loc3_15) eqM2S14N31Loc3_16) eqM2S14N31Loc3_17) eqM2S14N31Loc3_18) eqM2S14N31Loc3_19) eqM2S14N31Loc3_20) eqM2S14N31Loc3_21) eqM2S14N31Loc3_22) eqM2S14N31Loc3_23) eqM2S14N31Loc3_24) eqM2S14N31Loc3_25) eqM2S14N31Loc3_26) eqM2S14N31Loc3_27) eqM2S14N31Loc3_28) eqM2S14N31Loc3_29) eqM2S14N31Loc3_30) eqM2S14N31Loc3_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=3) (by decide) (l:=rowM2S14N31Loc3) (by decide)

end BookExtension.Flags
