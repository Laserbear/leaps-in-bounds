import BookExtension.Moment2S14N31Loc13Part0
import BookExtension.Moment2S14N31Loc13Part1
import BookExtension.Moment2S14N31Loc13Part2
import BookExtension.Moment2S14N31Loc13Part3
import BookExtension.Moment2S14N31Loc13Part4
import BookExtension.Moment2S14N31Loc13Part5
import BookExtension.Moment2S14N31Loc13Part6
import BookExtension.Moment2S14N31Loc13Part7
import BookExtension.Moment2S14N31Loc13Part8
import BookExtension.Moment2S14N31Loc13Part9
import BookExtension.Moment2S14N31Loc13Part10
import BookExtension.Moment2S14N31Loc13Part11
import BookExtension.Moment2S14N31Loc13Part12
import BookExtension.Moment2S14N31Loc13Part13
import BookExtension.Moment2S14N31Loc13Part14
import BookExtension.Moment2S14N31Loc13Part15
import BookExtension.Moment2S14N31Loc13Part16
import BookExtension.Moment2S14N31Loc13Part17
import BookExtension.Moment2S14N31Loc13Part18

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc13 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc13_0) pieceM2S14N31Loc13_1) pieceM2S14N31Loc13_2) pieceM2S14N31Loc13_3) pieceM2S14N31Loc13_4) pieceM2S14N31Loc13_5) pieceM2S14N31Loc13_6) pieceM2S14N31Loc13_7) pieceM2S14N31Loc13_8) pieceM2S14N31Loc13_9) pieceM2S14N31Loc13_10) pieceM2S14N31Loc13_11) pieceM2S14N31Loc13_12) pieceM2S14N31Loc13_13) pieceM2S14N31Loc13_14) pieceM2S14N31Loc13_15) pieceM2S14N31Loc13_16) pieceM2S14N31Loc13_17) pieceM2S14N31Loc13_18) pieceM2S14N31Loc13_19) pieceM2S14N31Loc13_20) pieceM2S14N31Loc13_21) pieceM2S14N31Loc13_22) pieceM2S14N31Loc13_23) pieceM2S14N31Loc13_24) pieceM2S14N31Loc13_25) pieceM2S14N31Loc13_26) pieceM2S14N31Loc13_27) pieceM2S14N31Loc13_28) pieceM2S14N31Loc13_29) pieceM2S14N31Loc13_30) pieceM2S14N31Loc13_31)

theorem paidM2S14N31Loc13 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc13 := by
  have eq : combine chunkM2S14N31Loc13 32 = allM2S14N31Loc13 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc13) eqM2S14N31Loc13_0) eqM2S14N31Loc13_1) eqM2S14N31Loc13_2) eqM2S14N31Loc13_3) eqM2S14N31Loc13_4) eqM2S14N31Loc13_5) eqM2S14N31Loc13_6) eqM2S14N31Loc13_7) eqM2S14N31Loc13_8) eqM2S14N31Loc13_9) eqM2S14N31Loc13_10) eqM2S14N31Loc13_11) eqM2S14N31Loc13_12) eqM2S14N31Loc13_13) eqM2S14N31Loc13_14) eqM2S14N31Loc13_15) eqM2S14N31Loc13_16) eqM2S14N31Loc13_17) eqM2S14N31Loc13_18) eqM2S14N31Loc13_19) eqM2S14N31Loc13_20) eqM2S14N31Loc13_21) eqM2S14N31Loc13_22) eqM2S14N31Loc13_23) eqM2S14N31Loc13_24) eqM2S14N31Loc13_25) eqM2S14N31Loc13_26) eqM2S14N31Loc13_27) eqM2S14N31Loc13_28) eqM2S14N31Loc13_29) eqM2S14N31Loc13_30) eqM2S14N31Loc13_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=13) (by decide) (l:=rowM2S14N31Loc13) (by decide)

end BookExtension.Flags
