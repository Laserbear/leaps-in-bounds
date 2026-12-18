import BookExtension.Atlas2L0Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_0_0 : levelCheck 0 1 S2_0 S2_1 E2_0 0 1 = true := by decide +kernel

end BookExtension.Flags
