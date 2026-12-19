import BookExtension.Moment2S14N31Loc21Part0
import BookExtension.Moment2S14N31Loc21Part1
import BookExtension.Moment2S14N31Loc21Part2
import BookExtension.Moment2S14N31Loc21Part3
import BookExtension.Moment2S14N31Loc21Part4

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc21 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc21_0) pieceM2S14N31Loc21_1) pieceM2S14N31Loc21_2) pieceM2S14N31Loc21_3) pieceM2S14N31Loc21_4) pieceM2S14N31Loc21_5) pieceM2S14N31Loc21_6) pieceM2S14N31Loc21_7) pieceM2S14N31Loc21_8) pieceM2S14N31Loc21_9) pieceM2S14N31Loc21_10) pieceM2S14N31Loc21_11) pieceM2S14N31Loc21_12) pieceM2S14N31Loc21_13) pieceM2S14N31Loc21_14) pieceM2S14N31Loc21_15) pieceM2S14N31Loc21_16) pieceM2S14N31Loc21_17) pieceM2S14N31Loc21_18) pieceM2S14N31Loc21_19) pieceM2S14N31Loc21_20) pieceM2S14N31Loc21_21) pieceM2S14N31Loc21_22) pieceM2S14N31Loc21_23) pieceM2S14N31Loc21_24) pieceM2S14N31Loc21_25) pieceM2S14N31Loc21_26) pieceM2S14N31Loc21_27) pieceM2S14N31Loc21_28) pieceM2S14N31Loc21_29) pieceM2S14N31Loc21_30) pieceM2S14N31Loc21_31)

theorem paidM2S14N31Loc21 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc21 := by
  have eq : combine chunkM2S14N31Loc21 32 = allM2S14N31Loc21 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc21) eqM2S14N31Loc21_0) eqM2S14N31Loc21_1) eqM2S14N31Loc21_2) eqM2S14N31Loc21_3) eqM2S14N31Loc21_4) eqM2S14N31Loc21_5) eqM2S14N31Loc21_6) eqM2S14N31Loc21_7) eqM2S14N31Loc21_8) eqM2S14N31Loc21_9) eqM2S14N31Loc21_10) eqM2S14N31Loc21_11) eqM2S14N31Loc21_12) eqM2S14N31Loc21_13) eqM2S14N31Loc21_14) eqM2S14N31Loc21_15) eqM2S14N31Loc21_16) eqM2S14N31Loc21_17) eqM2S14N31Loc21_18) eqM2S14N31Loc21_19) eqM2S14N31Loc21_20) eqM2S14N31Loc21_21) eqM2S14N31Loc21_22) eqM2S14N31Loc21_23) eqM2S14N31Loc21_24) eqM2S14N31Loc21_25) eqM2S14N31Loc21_26) eqM2S14N31Loc21_27) eqM2S14N31Loc21_28) eqM2S14N31Loc21_29) eqM2S14N31Loc21_30) eqM2S14N31Loc21_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=21) (by decide) (l:=rowM2S14N31Loc21) (by decide)

end BookExtension.Flags
