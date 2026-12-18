import BookExtension.Atlas2L6Data
import BookExtension.Atlas2L5Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_6_2 : levelCheck 6 1 S2_6 S2_7 E2_6 48 21 = true := by decide +kernel

end BookExtension.Flags
