import BookExtension.Moment2S14N31Loc15Part0
import BookExtension.Moment2S14N31Loc15Part1
import BookExtension.Moment2S14N31Loc15Part2
import BookExtension.Moment2S14N31Loc15Part3

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc15 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc15_0) pieceM2S14N31Loc15_1) pieceM2S14N31Loc15_2) pieceM2S14N31Loc15_3) pieceM2S14N31Loc15_4) pieceM2S14N31Loc15_5) pieceM2S14N31Loc15_6) pieceM2S14N31Loc15_7) pieceM2S14N31Loc15_8) pieceM2S14N31Loc15_9) pieceM2S14N31Loc15_10) pieceM2S14N31Loc15_11) pieceM2S14N31Loc15_12) pieceM2S14N31Loc15_13) pieceM2S14N31Loc15_14) pieceM2S14N31Loc15_15) pieceM2S14N31Loc15_16) pieceM2S14N31Loc15_17) pieceM2S14N31Loc15_18) pieceM2S14N31Loc15_19) pieceM2S14N31Loc15_20) pieceM2S14N31Loc15_21) pieceM2S14N31Loc15_22) pieceM2S14N31Loc15_23) pieceM2S14N31Loc15_24) pieceM2S14N31Loc15_25) pieceM2S14N31Loc15_26) pieceM2S14N31Loc15_27) pieceM2S14N31Loc15_28) pieceM2S14N31Loc15_29) pieceM2S14N31Loc15_30) pieceM2S14N31Loc15_31)

theorem paidM2S14N31Loc15 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc15 := by
  have eq : combine chunkM2S14N31Loc15 32 = allM2S14N31Loc15 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc15) eqM2S14N31Loc15_0) eqM2S14N31Loc15_1) eqM2S14N31Loc15_2) eqM2S14N31Loc15_3) eqM2S14N31Loc15_4) eqM2S14N31Loc15_5) eqM2S14N31Loc15_6) eqM2S14N31Loc15_7) eqM2S14N31Loc15_8) eqM2S14N31Loc15_9) eqM2S14N31Loc15_10) eqM2S14N31Loc15_11) eqM2S14N31Loc15_12) eqM2S14N31Loc15_13) eqM2S14N31Loc15_14) eqM2S14N31Loc15_15) eqM2S14N31Loc15_16) eqM2S14N31Loc15_17) eqM2S14N31Loc15_18) eqM2S14N31Loc15_19) eqM2S14N31Loc15_20) eqM2S14N31Loc15_21) eqM2S14N31Loc15_22) eqM2S14N31Loc15_23) eqM2S14N31Loc15_24) eqM2S14N31Loc15_25) eqM2S14N31Loc15_26) eqM2S14N31Loc15_27) eqM2S14N31Loc15_28) eqM2S14N31Loc15_29) eqM2S14N31Loc15_30) eqM2S14N31Loc15_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=15) (by decide) (l:=rowM2S14N31Loc15) (by decide)

end BookExtension.Flags
