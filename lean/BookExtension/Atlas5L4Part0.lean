import BookExtension.Atlas5L4Data
import BookExtension.Atlas5L3Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_4_0 : fullCheck 4 S5_4 S5_5 E5_4 0 11 = true := by decide +kernel

end BookExtension.Flags
