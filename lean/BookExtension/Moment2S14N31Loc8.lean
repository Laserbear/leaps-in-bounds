import BookExtension.Moment2S14N31Loc8Part0
import BookExtension.Moment2S14N31Loc8Part1
import BookExtension.Moment2S14N31Loc8Part2
import BookExtension.Moment2S14N31Loc8Part3
import BookExtension.Moment2S14N31Loc8Part4
import BookExtension.Moment2S14N31Loc8Part5
import BookExtension.Moment2S14N31Loc8Part6
import BookExtension.Moment2S14N31Loc8Part7
import BookExtension.Moment2S14N31Loc8Part8
import BookExtension.Moment2S14N31Loc8Part9
import BookExtension.Moment2S14N31Loc8Part10
import BookExtension.Moment2S14N31Loc8Part11
import BookExtension.Moment2S14N31Loc8Part12
import BookExtension.Moment2S14N31Loc8Part13
import BookExtension.Moment2S14N31Loc8Part14
import BookExtension.Moment2S14N31Loc8Part15
import BookExtension.Moment2S14N31Loc8Part16
import BookExtension.Moment2S14N31Loc8Part17
import BookExtension.Moment2S14N31Loc8Part18
import BookExtension.Moment2S14N31Loc8Part19

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc8 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc8_0) pieceM2S14N31Loc8_1) pieceM2S14N31Loc8_2) pieceM2S14N31Loc8_3) pieceM2S14N31Loc8_4) pieceM2S14N31Loc8_5) pieceM2S14N31Loc8_6) pieceM2S14N31Loc8_7) pieceM2S14N31Loc8_8) pieceM2S14N31Loc8_9) pieceM2S14N31Loc8_10) pieceM2S14N31Loc8_11) pieceM2S14N31Loc8_12) pieceM2S14N31Loc8_13) pieceM2S14N31Loc8_14) pieceM2S14N31Loc8_15) pieceM2S14N31Loc8_16) pieceM2S14N31Loc8_17) pieceM2S14N31Loc8_18) pieceM2S14N31Loc8_19) pieceM2S14N31Loc8_20) pieceM2S14N31Loc8_21) pieceM2S14N31Loc8_22) pieceM2S14N31Loc8_23) pieceM2S14N31Loc8_24) pieceM2S14N31Loc8_25) pieceM2S14N31Loc8_26) pieceM2S14N31Loc8_27) pieceM2S14N31Loc8_28) pieceM2S14N31Loc8_29) pieceM2S14N31Loc8_30) pieceM2S14N31Loc8_31)

theorem paidM2S14N31Loc8 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc8 := by
  have eq : combine chunkM2S14N31Loc8 32 = allM2S14N31Loc8 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc8) eqM2S14N31Loc8_0) eqM2S14N31Loc8_1) eqM2S14N31Loc8_2) eqM2S14N31Loc8_3) eqM2S14N31Loc8_4) eqM2S14N31Loc8_5) eqM2S14N31Loc8_6) eqM2S14N31Loc8_7) eqM2S14N31Loc8_8) eqM2S14N31Loc8_9) eqM2S14N31Loc8_10) eqM2S14N31Loc8_11) eqM2S14N31Loc8_12) eqM2S14N31Loc8_13) eqM2S14N31Loc8_14) eqM2S14N31Loc8_15) eqM2S14N31Loc8_16) eqM2S14N31Loc8_17) eqM2S14N31Loc8_18) eqM2S14N31Loc8_19) eqM2S14N31Loc8_20) eqM2S14N31Loc8_21) eqM2S14N31Loc8_22) eqM2S14N31Loc8_23) eqM2S14N31Loc8_24) eqM2S14N31Loc8_25) eqM2S14N31Loc8_26) eqM2S14N31Loc8_27) eqM2S14N31Loc8_28) eqM2S14N31Loc8_29) eqM2S14N31Loc8_30) eqM2S14N31Loc8_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=8) (by decide) (l:=rowM2S14N31Loc8) (by decide)

end BookExtension.Flags
