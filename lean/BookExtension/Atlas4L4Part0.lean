import BookExtension.Atlas4L4Data
import BookExtension.Atlas4L3Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_4_0 : levelCheck 4 3 S4_4 S4_5 E4_4 0 11 = true := by decide +kernel

end BookExtension.Flags
