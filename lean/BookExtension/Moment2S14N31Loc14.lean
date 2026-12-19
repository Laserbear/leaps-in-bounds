import BookExtension.Moment2S14N31Loc14Part0
import BookExtension.Moment2S14N31Loc14Part1
import BookExtension.Moment2S14N31Loc14Part2
import BookExtension.Moment2S14N31Loc14Part3
import BookExtension.Moment2S14N31Loc14Part4
import BookExtension.Moment2S14N31Loc14Part5
import BookExtension.Moment2S14N31Loc14Part6
import BookExtension.Moment2S14N31Loc14Part7
import BookExtension.Moment2S14N31Loc14Part8
import BookExtension.Moment2S14N31Loc14Part9
import BookExtension.Moment2S14N31Loc14Part10
import BookExtension.Moment2S14N31Loc14Part11
import BookExtension.Moment2S14N31Loc14Part12
import BookExtension.Moment2S14N31Loc14Part13
import BookExtension.Moment2S14N31Loc14Part14
import BookExtension.Moment2S14N31Loc14Part15
import BookExtension.Moment2S14N31Loc14Part16
import BookExtension.Moment2S14N31Loc14Part17
import BookExtension.Moment2S14N31Loc14Part18
import BookExtension.Moment2S14N31Loc14Part19

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc14 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc14_0) pieceM2S14N31Loc14_1) pieceM2S14N31Loc14_2) pieceM2S14N31Loc14_3) pieceM2S14N31Loc14_4) pieceM2S14N31Loc14_5) pieceM2S14N31Loc14_6) pieceM2S14N31Loc14_7) pieceM2S14N31Loc14_8) pieceM2S14N31Loc14_9) pieceM2S14N31Loc14_10) pieceM2S14N31Loc14_11) pieceM2S14N31Loc14_12) pieceM2S14N31Loc14_13) pieceM2S14N31Loc14_14) pieceM2S14N31Loc14_15) pieceM2S14N31Loc14_16) pieceM2S14N31Loc14_17) pieceM2S14N31Loc14_18) pieceM2S14N31Loc14_19) pieceM2S14N31Loc14_20) pieceM2S14N31Loc14_21) pieceM2S14N31Loc14_22) pieceM2S14N31Loc14_23) pieceM2S14N31Loc14_24) pieceM2S14N31Loc14_25) pieceM2S14N31Loc14_26) pieceM2S14N31Loc14_27) pieceM2S14N31Loc14_28) pieceM2S14N31Loc14_29) pieceM2S14N31Loc14_30) pieceM2S14N31Loc14_31)

theorem paidM2S14N31Loc14 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc14 := by
  have eq : combine chunkM2S14N31Loc14 32 = allM2S14N31Loc14 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc14) eqM2S14N31Loc14_0) eqM2S14N31Loc14_1) eqM2S14N31Loc14_2) eqM2S14N31Loc14_3) eqM2S14N31Loc14_4) eqM2S14N31Loc14_5) eqM2S14N31Loc14_6) eqM2S14N31Loc14_7) eqM2S14N31Loc14_8) eqM2S14N31Loc14_9) eqM2S14N31Loc14_10) eqM2S14N31Loc14_11) eqM2S14N31Loc14_12) eqM2S14N31Loc14_13) eqM2S14N31Loc14_14) eqM2S14N31Loc14_15) eqM2S14N31Loc14_16) eqM2S14N31Loc14_17) eqM2S14N31Loc14_18) eqM2S14N31Loc14_19) eqM2S14N31Loc14_20) eqM2S14N31Loc14_21) eqM2S14N31Loc14_22) eqM2S14N31Loc14_23) eqM2S14N31Loc14_24) eqM2S14N31Loc14_25) eqM2S14N31Loc14_26) eqM2S14N31Loc14_27) eqM2S14N31Loc14_28) eqM2S14N31Loc14_29) eqM2S14N31Loc14_30) eqM2S14N31Loc14_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=14) (by decide) (l:=rowM2S14N31Loc14) (by decide)

end BookExtension.Flags
