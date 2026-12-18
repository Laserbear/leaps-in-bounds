import BookExtension.Atlas6L4Data
import BookExtension.Atlas6L3Data

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem V6_4_0 : fullCheck 4 S6_4 S6_5 E6_4 0 11 = true := by decide +kernel

end BookExtension.Flags
