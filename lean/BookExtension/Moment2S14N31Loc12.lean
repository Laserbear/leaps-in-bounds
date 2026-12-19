import BookExtension.Moment2S14N31Loc12Part0
import BookExtension.Moment2S14N31Loc12Part1
import BookExtension.Moment2S14N31Loc12Part2
import BookExtension.Moment2S14N31Loc12Part3
import BookExtension.Moment2S14N31Loc12Part4
import BookExtension.Moment2S14N31Loc12Part5
import BookExtension.Moment2S14N31Loc12Part6
import BookExtension.Moment2S14N31Loc12Part7
import BookExtension.Moment2S14N31Loc12Part8
import BookExtension.Moment2S14N31Loc12Part9
import BookExtension.Moment2S14N31Loc12Part10
import BookExtension.Moment2S14N31Loc12Part11
import BookExtension.Moment2S14N31Loc12Part12
import BookExtension.Moment2S14N31Loc12Part13
import BookExtension.Moment2S14N31Loc12Part14
import BookExtension.Moment2S14N31Loc12Part15
import BookExtension.Moment2S14N31Loc12Part16
import BookExtension.Moment2S14N31Loc12Part17
import BookExtension.Moment2S14N31Loc12Part18
import BookExtension.Moment2S14N31Loc12Part19
import BookExtension.Moment2S14N31Loc12Part20

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def allM2S14N31Loc12 : Packet := (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus (plus blank pieceM2S14N31Loc12_0) pieceM2S14N31Loc12_1) pieceM2S14N31Loc12_2) pieceM2S14N31Loc12_3) pieceM2S14N31Loc12_4) pieceM2S14N31Loc12_5) pieceM2S14N31Loc12_6) pieceM2S14N31Loc12_7) pieceM2S14N31Loc12_8) pieceM2S14N31Loc12_9) pieceM2S14N31Loc12_10) pieceM2S14N31Loc12_11) pieceM2S14N31Loc12_12) pieceM2S14N31Loc12_13) pieceM2S14N31Loc12_14) pieceM2S14N31Loc12_15) pieceM2S14N31Loc12_16) pieceM2S14N31Loc12_17) pieceM2S14N31Loc12_18) pieceM2S14N31Loc12_19) pieceM2S14N31Loc12_20) pieceM2S14N31Loc12_21) pieceM2S14N31Loc12_22) pieceM2S14N31Loc12_23) pieceM2S14N31Loc12_24) pieceM2S14N31Loc12_25) pieceM2S14N31Loc12_26) pieceM2S14N31Loc12_27) pieceM2S14N31Loc12_28) pieceM2S14N31Loc12_29) pieceM2S14N31Loc12_30) pieceM2S14N31Loc12_31)

theorem paidM2S14N31Loc12 {A : Mat 31} (h : Avoiding 1 13 A) :
    Nonpos (freq A 8 S2_8) allM2S14N31Loc12 := by
  have eq : combine chunkM2S14N31Loc12 32 = allM2S14N31Loc12 := (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (appendPack (startPack chunkM2S14N31Loc12) eqM2S14N31Loc12_0) eqM2S14N31Loc12_1) eqM2S14N31Loc12_2) eqM2S14N31Loc12_3) eqM2S14N31Loc12_4) eqM2S14N31Loc12_5) eqM2S14N31Loc12_6) eqM2S14N31Loc12_7) eqM2S14N31Loc12_8) eqM2S14N31Loc12_9) eqM2S14N31Loc12_10) eqM2S14N31Loc12_11) eqM2S14N31Loc12_12) eqM2S14N31Loc12_13) eqM2S14N31Loc12_14) eqM2S14N31Loc12_15) eqM2S14N31Loc12_16) eqM2S14N31Loc12_17) eqM2S14N31Loc12_18) eqM2S14N31Loc12_19) eqM2S14N31Loc12_20) eqM2S14N31Loc12_21) eqM2S14N31Loc12_22) eqM2S14N31Loc12_23) eqM2S14N31Loc12_24) eqM2S14N31Loc12_25) eqM2S14N31Loc12_26) eqM2S14N31Loc12_27) eqM2S14N31Loc12_28) eqM2S14N31Loc12_29) eqM2S14N31Loc12_30) eqM2S14N31Loc12_31)
  rw [←eq]
  exact local_ok h (by decide) (by decide) V2_5 V2_6 V2_7 (i:=12) (by decide) (l:=rowM2S14N31Loc12) (by decide)

end BookExtension.Flags
