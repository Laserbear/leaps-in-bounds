import BookExtension.Moment2S14N31Loc1Part0
import BookExtension.Moment2S14N31Loc1Part1
import BookExtension.Moment2S14N31Loc1Part2
import BookExtension.Moment2S14N31Loc1Part3
import BookExtension.Moment2S14N31Loc1Part4
import BookExtension.Moment2S14N31Loc1Part5
import BookExtension.Moment2S14N31Loc1Part6
import BookExtension.Moment2S14N31Loc1Part7
import BookExtension.Moment2S14N31Loc1Part8
import BookExtension.Moment2S14N31Loc1Part9
import BookExtension.Moment2S14N31Loc1Part10
import BookExtension.Moment2S14N31Loc1Part11
import BookExtension.Moment2S14N31Loc1Part12
import BookExtension.Moment2S14N31Loc1Part13
import BookExtension.Moment2S14N31Loc1Part14
import BookExtension.Moment2S14N31Loc1Part15
import BookExtension.Moment2S14N31Loc1Part16
import BookExtension.Moment2S14N31Loc1Part17
import BookExtension.Moment2S14N31Loc1Part18
import BookExtension.Moment2S14N31Loc1Part19
import BookExtension.Moment2S14N31Loc1Part20
import BookExtension.Moment2S14N31Loc1Part21
import BookExtension.Moment2S14N31Loc1Part22
import BookExtension.Moment2S14N31Loc1Part23

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc1 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc1_0) pieceM2S14N31Loc1_1) pieceM2S14N31Loc1_2) pieceM2S14N31Loc1_3) pieceM2S14N31Loc1_4) pieceM2S14N31Loc1_5) pieceM2S14N31Loc1_6) pieceM2S14N31Loc1_7) pieceM2S14N31Loc1_8) pieceM2S14N31Loc1_9) pieceM2S14N31Loc1_10) pieceM2S14N31Loc1_11) pieceM2S14N31Loc1_12) pieceM2S14N31Loc1_13) pieceM2S14N31Loc1_14) pieceM2S14N31Loc1_15) pieceM2S14N31Loc1_16) pieceM2S14N31Loc1_17) pieceM2S14N31Loc1_18) pieceM2S14N31Loc1_19) pieceM2S14N31Loc1_20) pieceM2S14N31Loc1_21) pieceM2S14N31Loc1_22) pieceM2S14N31Loc1_23) pieceM2S14N31Loc1_24) pieceM2S14N31Loc1_25) pieceM2S14N31Loc1_26) pieceM2S14N31Loc1_27) pieceM2S14N31Loc1_28) pieceM2S14N31Loc1_29) pieceM2S14N31Loc1_30) pieceM2S14N31Loc1_31)

theorem paidM2S14N31Loc1 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc1 := by
  have eq : combine chunkM2S14N31Loc1 32 = allM2S14N31Loc1 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc1) eqM2S14N31Loc1_0) eqM2S14N31Loc1_1) eqM2S14N31Loc1_2) eqM2S14N31Loc1_3) eqM2S14N31Loc1_4) eqM2S14N31Loc1_5) eqM2S14N31Loc1_6) eqM2S14N31Loc1_7) eqM2S14N31Loc1_8) eqM2S14N31Loc1_9) eqM2S14N31Loc1_10) eqM2S14N31Loc1_11) eqM2S14N31Loc1_12) eqM2S14N31Loc1_13) eqM2S14N31Loc1_14) eqM2S14N31Loc1_15) eqM2S14N31Loc1_16) eqM2S14N31Loc1_17) eqM2S14N31Loc1_18) eqM2S14N31Loc1_19) eqM2S14N31Loc1_20) eqM2S14N31Loc1_21) eqM2S14N31Loc1_22) eqM2S14N31Loc1_23) eqM2S14N31Loc1_24) eqM2S14N31Loc1_25) eqM2S14N31Loc1_26) eqM2S14N31Loc1_27) eqM2S14N31Loc1_28) eqM2S14N31Loc1_29) eqM2S14N31Loc1_30) eqM2S14N31Loc1_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=1) (by decide) (l:=rowM2S14N31Loc1) (by decide)

end BookExtension.Flags
