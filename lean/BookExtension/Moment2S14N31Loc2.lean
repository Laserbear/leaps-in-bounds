import BookExtension.Moment2S14N31Loc2Part0
import BookExtension.Moment2S14N31Loc2Part1
import BookExtension.Moment2S14N31Loc2Part2
import BookExtension.Moment2S14N31Loc2Part3
import BookExtension.Moment2S14N31Loc2Part4
import BookExtension.Moment2S14N31Loc2Part5
import BookExtension.Moment2S14N31Loc2Part6
import BookExtension.Moment2S14N31Loc2Part7
import BookExtension.Moment2S14N31Loc2Part8
import BookExtension.Moment2S14N31Loc2Part9
import BookExtension.Moment2S14N31Loc2Part10
import BookExtension.Moment2S14N31Loc2Part11
import BookExtension.Moment2S14N31Loc2Part12
import BookExtension.Moment2S14N31Loc2Part13
import BookExtension.Moment2S14N31Loc2Part14
import BookExtension.Moment2S14N31Loc2Part15
import BookExtension.Moment2S14N31Loc2Part16
import BookExtension.Moment2S14N31Loc2Part17
import BookExtension.Moment2S14N31Loc2Part18
import BookExtension.Moment2S14N31Loc2Part19
import BookExtension.Moment2S14N31Loc2Part20
import BookExtension.Moment2S14N31Loc2Part21
import BookExtension.Moment2S14N31Loc2Part22
import BookExtension.Moment2S14N31Loc2Part23
import BookExtension.Moment2S14N31Loc2Part24
import BookExtension.Moment2S14N31Loc2Part25
import BookExtension.Moment2S14N31Loc2Part26
import BookExtension.Moment2S14N31Loc2Part27

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc2 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc2_0) pieceM2S14N31Loc2_1) pieceM2S14N31Loc2_2) pieceM2S14N31Loc2_3) pieceM2S14N31Loc2_4) pieceM2S14N31Loc2_5) pieceM2S14N31Loc2_6) pieceM2S14N31Loc2_7) pieceM2S14N31Loc2_8) pieceM2S14N31Loc2_9) pieceM2S14N31Loc2_10) pieceM2S14N31Loc2_11) pieceM2S14N31Loc2_12) pieceM2S14N31Loc2_13) pieceM2S14N31Loc2_14) pieceM2S14N31Loc2_15) pieceM2S14N31Loc2_16) pieceM2S14N31Loc2_17) pieceM2S14N31Loc2_18) pieceM2S14N31Loc2_19) pieceM2S14N31Loc2_20) pieceM2S14N31Loc2_21) pieceM2S14N31Loc2_22) pieceM2S14N31Loc2_23) pieceM2S14N31Loc2_24) pieceM2S14N31Loc2_25) pieceM2S14N31Loc2_26) pieceM2S14N31Loc2_27) pieceM2S14N31Loc2_28) pieceM2S14N31Loc2_29) pieceM2S14N31Loc2_30) pieceM2S14N31Loc2_31)

theorem paidM2S14N31Loc2 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc2 := by
  have eq : combine chunkM2S14N31Loc2 32 = allM2S14N31Loc2 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc2) eqM2S14N31Loc2_0) eqM2S14N31Loc2_1) eqM2S14N31Loc2_2) eqM2S14N31Loc2_3) eqM2S14N31Loc2_4) eqM2S14N31Loc2_5) eqM2S14N31Loc2_6) eqM2S14N31Loc2_7) eqM2S14N31Loc2_8) eqM2S14N31Loc2_9) eqM2S14N31Loc2_10) eqM2S14N31Loc2_11) eqM2S14N31Loc2_12) eqM2S14N31Loc2_13) eqM2S14N31Loc2_14) eqM2S14N31Loc2_15) eqM2S14N31Loc2_16) eqM2S14N31Loc2_17) eqM2S14N31Loc2_18) eqM2S14N31Loc2_19) eqM2S14N31Loc2_20) eqM2S14N31Loc2_21) eqM2S14N31Loc2_22) eqM2S14N31Loc2_23) eqM2S14N31Loc2_24) eqM2S14N31Loc2_25) eqM2S14N31Loc2_26) eqM2S14N31Loc2_27) eqM2S14N31Loc2_28) eqM2S14N31Loc2_29) eqM2S14N31Loc2_30) eqM2S14N31Loc2_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=2) (by decide) (l:=rowM2S14N31Loc2) (by decide)

end BookExtension.Flags
