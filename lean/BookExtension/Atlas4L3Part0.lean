import BookExtension.Atlas4L3Data
import BookExtension.Atlas4L2Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V4_3_0 : levelCheck 3 3 S4_3 S4_4 E4_3 0 4 = true := by decide +kernel

end BookExtension.Flags
