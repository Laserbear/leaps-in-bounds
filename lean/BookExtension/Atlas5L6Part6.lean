import BookExtension.Atlas5L6Data
import BookExtension.Atlas5L5Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V5_6_6 : levelCheck 6 4 S5_6 S5_7 E5_6 144 12 = true := by decide +kernel

end BookExtension.Flags
