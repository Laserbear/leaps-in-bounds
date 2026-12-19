import BookExtension.Moment2S14N31Loc11Part0
import BookExtension.Moment2S14N31Loc11Part1
import BookExtension.Moment2S14N31Loc11Part2

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc11 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc11_0) pieceM2S14N31Loc11_1) pieceM2S14N31Loc11_2) pieceM2S14N31Loc11_3) pieceM2S14N31Loc11_4) pieceM2S14N31Loc11_5) pieceM2S14N31Loc11_6) pieceM2S14N31Loc11_7) pieceM2S14N31Loc11_8) pieceM2S14N31Loc11_9) pieceM2S14N31Loc11_10) pieceM2S14N31Loc11_11) pieceM2S14N31Loc11_12) pieceM2S14N31Loc11_13) pieceM2S14N31Loc11_14) pieceM2S14N31Loc11_15) pieceM2S14N31Loc11_16) pieceM2S14N31Loc11_17) pieceM2S14N31Loc11_18) pieceM2S14N31Loc11_19) pieceM2S14N31Loc11_20) pieceM2S14N31Loc11_21) pieceM2S14N31Loc11_22) pieceM2S14N31Loc11_23) pieceM2S14N31Loc11_24) pieceM2S14N31Loc11_25) pieceM2S14N31Loc11_26) pieceM2S14N31Loc11_27) pieceM2S14N31Loc11_28) pieceM2S14N31Loc11_29) pieceM2S14N31Loc11_30) pieceM2S14N31Loc11_31)

theorem paidM2S14N31Loc11 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc11 := by
  have eq : combine chunkM2S14N31Loc11 32 = allM2S14N31Loc11 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc11) eqM2S14N31Loc11_0) eqM2S14N31Loc11_1) eqM2S14N31Loc11_2) eqM2S14N31Loc11_3) eqM2S14N31Loc11_4) eqM2S14N31Loc11_5) eqM2S14N31Loc11_6) eqM2S14N31Loc11_7) eqM2S14N31Loc11_8) eqM2S14N31Loc11_9) eqM2S14N31Loc11_10) eqM2S14N31Loc11_11) eqM2S14N31Loc11_12) eqM2S14N31Loc11_13) eqM2S14N31Loc11_14) eqM2S14N31Loc11_15) eqM2S14N31Loc11_16) eqM2S14N31Loc11_17) eqM2S14N31Loc11_18) eqM2S14N31Loc11_19) eqM2S14N31Loc11_20) eqM2S14N31Loc11_21) eqM2S14N31Loc11_22) eqM2S14N31Loc11_23) eqM2S14N31Loc11_24) eqM2S14N31Loc11_25) eqM2S14N31Loc11_26) eqM2S14N31Loc11_27) eqM2S14N31Loc11_28) eqM2S14N31Loc11_29) eqM2S14N31Loc11_30) eqM2S14N31Loc11_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=11) (by decide) (l:=rowM2S14N31Loc11) (by decide)

end BookExtension.Flags
