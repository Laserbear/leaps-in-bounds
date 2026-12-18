import BookExtension.Atlas5L5Data
import BookExtension.Atlas5L4Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_5_0 : fullCheck 5 S5_5 S5_6 E5_5 0 34 = true := by decide +kernel

end BookExtension.Flags
