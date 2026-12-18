import BookExtension.Atlas6L2Data
import BookExtension.Atlas6L1Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_2_0 : fullCheck 2 S6_2 S6_3 E6_2 0 2 = true := by decide +kernel

end BookExtension.Flags
