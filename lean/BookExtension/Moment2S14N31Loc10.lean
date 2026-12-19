import BookExtension.Moment2S14N31Loc10Part0
import BookExtension.Moment2S14N31Loc10Part1
import BookExtension.Moment2S14N31Loc10Part2
import BookExtension.Moment2S14N31Loc10Part3
import BookExtension.Moment2S14N31Loc10Part4
import BookExtension.Moment2S14N31Loc10Part5
import BookExtension.Moment2S14N31Loc10Part6
import BookExtension.Moment2S14N31Loc10Part7
import BookExtension.Moment2S14N31Loc10Part8
import BookExtension.Moment2S14N31Loc10Part9
import BookExtension.Moment2S14N31Loc10Part10
import BookExtension.Moment2S14N31Loc10Part11
import BookExtension.Moment2S14N31Loc10Part12

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc10 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc10_0) pieceM2S14N31Loc10_1) pieceM2S14N31Loc10_2) pieceM2S14N31Loc10_3) pieceM2S14N31Loc10_4) pieceM2S14N31Loc10_5) pieceM2S14N31Loc10_6) pieceM2S14N31Loc10_7) pieceM2S14N31Loc10_8) pieceM2S14N31Loc10_9) pieceM2S14N31Loc10_10) pieceM2S14N31Loc10_11) pieceM2S14N31Loc10_12) pieceM2S14N31Loc10_13) pieceM2S14N31Loc10_14) pieceM2S14N31Loc10_15) pieceM2S14N31Loc10_16) pieceM2S14N31Loc10_17) pieceM2S14N31Loc10_18) pieceM2S14N31Loc10_19) pieceM2S14N31Loc10_20) pieceM2S14N31Loc10_21) pieceM2S14N31Loc10_22) pieceM2S14N31Loc10_23) pieceM2S14N31Loc10_24) pieceM2S14N31Loc10_25) pieceM2S14N31Loc10_26) pieceM2S14N31Loc10_27) pieceM2S14N31Loc10_28) pieceM2S14N31Loc10_29) pieceM2S14N31Loc10_30) pieceM2S14N31Loc10_31)

theorem paidM2S14N31Loc10 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc10 := by
  have eq : combine chunkM2S14N31Loc10 32 = allM2S14N31Loc10 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc10) eqM2S14N31Loc10_0) eqM2S14N31Loc10_1) eqM2S14N31Loc10_2) eqM2S14N31Loc10_3) eqM2S14N31Loc10_4) eqM2S14N31Loc10_5) eqM2S14N31Loc10_6) eqM2S14N31Loc10_7) eqM2S14N31Loc10_8) eqM2S14N31Loc10_9) eqM2S14N31Loc10_10) eqM2S14N31Loc10_11) eqM2S14N31Loc10_12) eqM2S14N31Loc10_13) eqM2S14N31Loc10_14) eqM2S14N31Loc10_15) eqM2S14N31Loc10_16) eqM2S14N31Loc10_17) eqM2S14N31Loc10_18) eqM2S14N31Loc10_19) eqM2S14N31Loc10_20) eqM2S14N31Loc10_21) eqM2S14N31Loc10_22) eqM2S14N31Loc10_23) eqM2S14N31Loc10_24) eqM2S14N31Loc10_25) eqM2S14N31Loc10_26) eqM2S14N31Loc10_27) eqM2S14N31Loc10_28) eqM2S14N31Loc10_29) eqM2S14N31Loc10_30) eqM2S14N31Loc10_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=10) (by decide) (l:=rowM2S14N31Loc10) (by decide)

end BookExtension.Flags
