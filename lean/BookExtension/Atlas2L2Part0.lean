import BookExtension.Atlas2L2Data
import BookExtension.Atlas2L1Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_2_0 : levelCheck 2 1 S2_2 S2_3 E2_2 0 2 = true := by decide +kernel

end BookExtension.Flags
