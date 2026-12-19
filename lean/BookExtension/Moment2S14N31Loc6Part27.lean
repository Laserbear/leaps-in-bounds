import BookExtension.Moment2S14N31Loc6Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

def pieceM2S14N31Loc6_27 : Packet := ⟨0x0, 0⟩

theorem eqM2S14N31Loc6_27 : chunkM2S14N31Loc6 27 = pieceM2S14N31Loc6_27 := by decide +kernel

end BookExtension.Flags
