import BookExtension.Moment2S14N31Loc5Part0
import BookExtension.Moment2S14N31Loc5Part1
import BookExtension.Moment2S14N31Loc5Part2
import BookExtension.Moment2S14N31Loc5Part3
import BookExtension.Moment2S14N31Loc5Part4
import BookExtension.Moment2S14N31Loc5Part5
import BookExtension.Moment2S14N31Loc5Part6
import BookExtension.Moment2S14N31Loc5Part7
import BookExtension.Moment2S14N31Loc5Part8
import BookExtension.Moment2S14N31Loc5Part9
import BookExtension.Moment2S14N31Loc5Part10
import BookExtension.Moment2S14N31Loc5Part11
import BookExtension.Moment2S14N31Loc5Part12
import BookExtension.Moment2S14N31Loc5Part13
import BookExtension.Moment2S14N31Loc5Part14
import BookExtension.Moment2S14N31Loc5Part15
import BookExtension.Moment2S14N31Loc5Part16
import BookExtension.Moment2S14N31Loc5Part17
import BookExtension.Moment2S14N31Loc5Part18
import BookExtension.Moment2S14N31Loc5Part19
import BookExtension.Moment2S14N31Loc5Part20
import BookExtension.Moment2S14N31Loc5Part21
import BookExtension.Moment2S14N31Loc5Part22
import BookExtension.Moment2S14N31Loc5Part23
import BookExtension.Moment2S14N31Loc5Part24
import BookExtension.Moment2S14N31Loc5Part25
import BookExtension.Moment2S14N31Loc5Part26

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc5 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc5_0) pieceM2S14N31Loc5_1) pieceM2S14N31Loc5_2) pieceM2S14N31Loc5_3) pieceM2S14N31Loc5_4) pieceM2S14N31Loc5_5) pieceM2S14N31Loc5_6) pieceM2S14N31Loc5_7) pieceM2S14N31Loc5_8) pieceM2S14N31Loc5_9) pieceM2S14N31Loc5_10) pieceM2S14N31Loc5_11) pieceM2S14N31Loc5_12) pieceM2S14N31Loc5_13) pieceM2S14N31Loc5_14) pieceM2S14N31Loc5_15) pieceM2S14N31Loc5_16) pieceM2S14N31Loc5_17) pieceM2S14N31Loc5_18) pieceM2S14N31Loc5_19) pieceM2S14N31Loc5_20) pieceM2S14N31Loc5_21) pieceM2S14N31Loc5_22) pieceM2S14N31Loc5_23) pieceM2S14N31Loc5_24) pieceM2S14N31Loc5_25) pieceM2S14N31Loc5_26) pieceM2S14N31Loc5_27) pieceM2S14N31Loc5_28) pieceM2S14N31Loc5_29) pieceM2S14N31Loc5_30) pieceM2S14N31Loc5_31)

theorem paidM2S14N31Loc5 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc5 := by
  have eq : combine chunkM2S14N31Loc5 32 = allM2S14N31Loc5 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc5) eqM2S14N31Loc5_0) eqM2S14N31Loc5_1) eqM2S14N31Loc5_2) eqM2S14N31Loc5_3) eqM2S14N31Loc5_4) eqM2S14N31Loc5_5) eqM2S14N31Loc5_6) eqM2S14N31Loc5_7) eqM2S14N31Loc5_8) eqM2S14N31Loc5_9) eqM2S14N31Loc5_10) eqM2S14N31Loc5_11) eqM2S14N31Loc5_12) eqM2S14N31Loc5_13) eqM2S14N31Loc5_14) eqM2S14N31Loc5_15) eqM2S14N31Loc5_16) eqM2S14N31Loc5_17) eqM2S14N31Loc5_18) eqM2S14N31Loc5_19) eqM2S14N31Loc5_20) eqM2S14N31Loc5_21) eqM2S14N31Loc5_22) eqM2S14N31Loc5_23) eqM2S14N31Loc5_24) eqM2S14N31Loc5_25) eqM2S14N31Loc5_26) eqM2S14N31Loc5_27) eqM2S14N31Loc5_28) eqM2S14N31Loc5_29) eqM2S14N31Loc5_30) eqM2S14N31Loc5_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=5) (by decide) (l:=rowM2S14N31Loc5) (by decide)

end BookExtension.Flags
