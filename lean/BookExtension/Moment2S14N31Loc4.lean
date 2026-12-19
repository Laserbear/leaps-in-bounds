import BookExtension.Moment2S14N31Loc4Part0
import BookExtension.Moment2S14N31Loc4Part1
import BookExtension.Moment2S14N31Loc4Part2
import BookExtension.Moment2S14N31Loc4Part3
import BookExtension.Moment2S14N31Loc4Part4
import BookExtension.Moment2S14N31Loc4Part5

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc4 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc4_0) pieceM2S14N31Loc4_1) pieceM2S14N31Loc4_2) pieceM2S14N31Loc4_3) pieceM2S14N31Loc4_4) pieceM2S14N31Loc4_5) pieceM2S14N31Loc4_6) pieceM2S14N31Loc4_7) pieceM2S14N31Loc4_8) pieceM2S14N31Loc4_9) pieceM2S14N31Loc4_10) pieceM2S14N31Loc4_11) pieceM2S14N31Loc4_12) pieceM2S14N31Loc4_13) pieceM2S14N31Loc4_14) pieceM2S14N31Loc4_15) pieceM2S14N31Loc4_16) pieceM2S14N31Loc4_17) pieceM2S14N31Loc4_18) pieceM2S14N31Loc4_19) pieceM2S14N31Loc4_20) pieceM2S14N31Loc4_21) pieceM2S14N31Loc4_22) pieceM2S14N31Loc4_23) pieceM2S14N31Loc4_24) pieceM2S14N31Loc4_25) pieceM2S14N31Loc4_26) pieceM2S14N31Loc4_27) pieceM2S14N31Loc4_28) pieceM2S14N31Loc4_29) pieceM2S14N31Loc4_30) pieceM2S14N31Loc4_31)

theorem paidM2S14N31Loc4 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc4 := by
  have eq : combine chunkM2S14N31Loc4 32 = allM2S14N31Loc4 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc4) eqM2S14N31Loc4_0) eqM2S14N31Loc4_1) eqM2S14N31Loc4_2) eqM2S14N31Loc4_3) eqM2S14N31Loc4_4) eqM2S14N31Loc4_5) eqM2S14N31Loc4_6) eqM2S14N31Loc4_7) eqM2S14N31Loc4_8) eqM2S14N31Loc4_9) eqM2S14N31Loc4_10) eqM2S14N31Loc4_11) eqM2S14N31Loc4_12) eqM2S14N31Loc4_13) eqM2S14N31Loc4_14) eqM2S14N31Loc4_15) eqM2S14N31Loc4_16) eqM2S14N31Loc4_17) eqM2S14N31Loc4_18) eqM2S14N31Loc4_19) eqM2S14N31Loc4_20) eqM2S14N31Loc4_21) eqM2S14N31Loc4_22) eqM2S14N31Loc4_23) eqM2S14N31Loc4_24) eqM2S14N31Loc4_25) eqM2S14N31Loc4_26) eqM2S14N31Loc4_27) eqM2S14N31Loc4_28) eqM2S14N31Loc4_29) eqM2S14N31Loc4_30) eqM2S14N31Loc4_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=4) (by decide) (l:=rowM2S14N31Loc4) (by decide)

end BookExtension.Flags
