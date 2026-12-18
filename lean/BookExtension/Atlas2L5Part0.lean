import BookExtension.Atlas2L5Data
import BookExtension.Atlas2L4Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_5_0 : levelCheck 5 1 S2_5 S2_6 E2_5 0 22 = true := by decide +kernel

end BookExtension.Flags
