import BookExtension.Moment2S14N31Loc18Part0
import BookExtension.Moment2S14N31Loc18Part1
import BookExtension.Moment2S14N31Loc18Part2
import BookExtension.Moment2S14N31Loc18Part3
import BookExtension.Moment2S14N31Loc18Part4
import BookExtension.Moment2S14N31Loc18Part5
import BookExtension.Moment2S14N31Loc18Part6
import BookExtension.Moment2S14N31Loc18Part7
import BookExtension.Moment2S14N31Loc18Part8

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc18 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc18_0) pieceM2S14N31Loc18_1) pieceM2S14N31Loc18_2) pieceM2S14N31Loc18_3) pieceM2S14N31Loc18_4) pieceM2S14N31Loc18_5) pieceM2S14N31Loc18_6) pieceM2S14N31Loc18_7) pieceM2S14N31Loc18_8) pieceM2S14N31Loc18_9) pieceM2S14N31Loc18_10) pieceM2S14N31Loc18_11) pieceM2S14N31Loc18_12) pieceM2S14N31Loc18_13) pieceM2S14N31Loc18_14) pieceM2S14N31Loc18_15) pieceM2S14N31Loc18_16) pieceM2S14N31Loc18_17) pieceM2S14N31Loc18_18) pieceM2S14N31Loc18_19) pieceM2S14N31Loc18_20) pieceM2S14N31Loc18_21) pieceM2S14N31Loc18_22) pieceM2S14N31Loc18_23) pieceM2S14N31Loc18_24) pieceM2S14N31Loc18_25) pieceM2S14N31Loc18_26) pieceM2S14N31Loc18_27) pieceM2S14N31Loc18_28) pieceM2S14N31Loc18_29) pieceM2S14N31Loc18_30) pieceM2S14N31Loc18_31)

theorem paidM2S14N31Loc18 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc18 := by
  have eq : combine chunkM2S14N31Loc18 32 = allM2S14N31Loc18 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc18) eqM2S14N31Loc18_0) eqM2S14N31Loc18_1) eqM2S14N31Loc18_2) eqM2S14N31Loc18_3) eqM2S14N31Loc18_4) eqM2S14N31Loc18_5) eqM2S14N31Loc18_6) eqM2S14N31Loc18_7) eqM2S14N31Loc18_8) eqM2S14N31Loc18_9) eqM2S14N31Loc18_10) eqM2S14N31Loc18_11) eqM2S14N31Loc18_12) eqM2S14N31Loc18_13) eqM2S14N31Loc18_14) eqM2S14N31Loc18_15) eqM2S14N31Loc18_16) eqM2S14N31Loc18_17) eqM2S14N31Loc18_18) eqM2S14N31Loc18_19) eqM2S14N31Loc18_20) eqM2S14N31Loc18_21) eqM2S14N31Loc18_22) eqM2S14N31Loc18_23) eqM2S14N31Loc18_24) eqM2S14N31Loc18_25) eqM2S14N31Loc18_26) eqM2S14N31Loc18_27) eqM2S14N31Loc18_28) eqM2S14N31Loc18_29) eqM2S14N31Loc18_30) eqM2S14N31Loc18_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=18) (by decide) (l:=rowM2S14N31Loc18) (by decide)

end BookExtension.Flags
