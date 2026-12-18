import BookExtension.Atlas2L7Data
import BookExtension.Atlas2L6Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V2_7_12 : levelCheck 7 1 S2_7 S2_8 E2_7 192 16 = true := by decide +kernel

end BookExtension.Flags
