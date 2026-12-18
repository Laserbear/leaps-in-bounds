import BookExtension.Atlas5L0Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_0_0 : fullCheck 0 S5_0 S5_1 E5_0 0 1 = true := by decide +kernel

end BookExtension.Flags
