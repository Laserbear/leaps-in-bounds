import BookExtension.Moment2S14N31Loc20Part0
import BookExtension.Moment2S14N31Loc20Part1
import BookExtension.Moment2S14N31Loc20Part2
import BookExtension.Moment2S14N31Loc20Part3
import BookExtension.Moment2S14N31Loc20Part4
import BookExtension.Moment2S14N31Loc20Part5
import BookExtension.Moment2S14N31Loc20Part6

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc20 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc20_0) pieceM2S14N31Loc20_1) pieceM2S14N31Loc20_2) pieceM2S14N31Loc20_3) pieceM2S14N31Loc20_4) pieceM2S14N31Loc20_5) pieceM2S14N31Loc20_6) pieceM2S14N31Loc20_7) pieceM2S14N31Loc20_8) pieceM2S14N31Loc20_9) pieceM2S14N31Loc20_10) pieceM2S14N31Loc20_11) pieceM2S14N31Loc20_12) pieceM2S14N31Loc20_13) pieceM2S14N31Loc20_14) pieceM2S14N31Loc20_15) pieceM2S14N31Loc20_16) pieceM2S14N31Loc20_17) pieceM2S14N31Loc20_18) pieceM2S14N31Loc20_19) pieceM2S14N31Loc20_20) pieceM2S14N31Loc20_21) pieceM2S14N31Loc20_22) pieceM2S14N31Loc20_23) pieceM2S14N31Loc20_24) pieceM2S14N31Loc20_25) pieceM2S14N31Loc20_26) pieceM2S14N31Loc20_27) pieceM2S14N31Loc20_28) pieceM2S14N31Loc20_29) pieceM2S14N31Loc20_30) pieceM2S14N31Loc20_31)

theorem paidM2S14N31Loc20 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc20 := by
  have eq : combine chunkM2S14N31Loc20 32 = allM2S14N31Loc20 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc20) eqM2S14N31Loc20_0) eqM2S14N31Loc20_1) eqM2S14N31Loc20_2) eqM2S14N31Loc20_3) eqM2S14N31Loc20_4) eqM2S14N31Loc20_5) eqM2S14N31Loc20_6) eqM2S14N31Loc20_7) eqM2S14N31Loc20_8) eqM2S14N31Loc20_9) eqM2S14N31Loc20_10) eqM2S14N31Loc20_11) eqM2S14N31Loc20_12) eqM2S14N31Loc20_13) eqM2S14N31Loc20_14) eqM2S14N31Loc20_15) eqM2S14N31Loc20_16) eqM2S14N31Loc20_17) eqM2S14N31Loc20_18) eqM2S14N31Loc20_19) eqM2S14N31Loc20_20) eqM2S14N31Loc20_21) eqM2S14N31Loc20_22) eqM2S14N31Loc20_23) eqM2S14N31Loc20_24) eqM2S14N31Loc20_25) eqM2S14N31Loc20_26) eqM2S14N31Loc20_27) eqM2S14N31Loc20_28) eqM2S14N31Loc20_29) eqM2S14N31Loc20_30) eqM2S14N31Loc20_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=20) (by decide) (l:=rowM2S14N31Loc20) (by decide)

end BookExtension.Flags
