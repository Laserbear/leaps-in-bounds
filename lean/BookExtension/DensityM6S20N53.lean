import BookExtension.Lower
import BookExtension.DensityM6S20N53Part0
import BookExtension.DensityM6S20N53Part1
import BookExtension.DensityM6S20N53Part2
import BookExtension.DensityM6S20N53Part3
import BookExtension.DensityM6S20N53Part4
import BookExtension.DensityM6S20N53Part5
import BookExtension.DensityM6S20N53Part6
import BookExtension.DensityM6S20N53Part7
import BookExtension.DensityM6S20N53Part8
import BookExtension.DensityM6S20N53Part9
import BookExtension.DensityM6S20N53Part10
import BookExtension.DensityM6S20N53Part11
import BookExtension.DensityM6S20N53Part12
import BookExtension.DensityM6S20N53Part13
import BookExtension.DensityM6S20N53Part14
import BookExtension.DensityM6S20N53Part15
import BookExtension.DensityM6S20N53Part16
import BookExtension.DensityM6S20N53Part17
import BookExtension.DensityM6S20N53Part18
import BookExtension.DensityM6S20N53Part19
import BookExtension.DensityM6S20N53Part20

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM6S20N53 (A : Mat 53) (h : Avoiding 5 19 A) : False := by
  have all : Nonpos (freq A 7 S6_7) (plus (plus (plus (plus packetM6S20N53_0 packetM6S20N53_1) (plus packetM6S20N53_2 (plus packetM6S20N53_3 packetM6S20N53_4))) (plus (plus packetM6S20N53_5 packetM6S20N53_6) (plus packetM6S20N53_7 (plus packetM6S20N53_8 packetM6S20N53_9)))) (plus (plus (plus packetM6S20N53_10 packetM6S20N53_11) (plus packetM6S20N53_12 (plus packetM6S20N53_13 packetM6S20N53_14))) (plus (plus packetM6S20N53_15 (plus packetM6S20N53_16 packetM6S20N53_17)) (plus packetM6S20N53_18 (plus packetM6S20N53_19 packetM6S20N53_20))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (negM6S20N53_0 h)
    (negM6S20N53_1 h))
    (Nonpos.plus (negM6S20N53_2 h)
    (Nonpos.plus (negM6S20N53_3 h)
    (negM6S20N53_4 h))))
    (Nonpos.plus (Nonpos.plus (negM6S20N53_5 h)
    (negM6S20N53_6 h))
    (Nonpos.plus (negM6S20N53_7 h)
    (Nonpos.plus (negM6S20N53_8 h)
    (negM6S20N53_9 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (negM6S20N53_10 h)
    (negM6S20N53_11 h))
    (Nonpos.plus (negM6S20N53_12 h)
    (Nonpos.plus (negM6S20N53_13 h)
    (negM6S20N53_14 h))))
    (Nonpos.plus (Nonpos.plus (negM6S20N53_15 h)
    (Nonpos.plus (negM6S20N53_16 h)
    (negM6S20N53_17 h)))
    (Nonpos.plus (negM6S20N53_18 h)
    (Nonpos.plus (negM6S20N53_19 h)
    (negM6S20N53_20 h))))))
  obtain ⟨i,hi,hp⟩ := witnessed6_7 h (by decide)
  apply conclude (n:=S6_7.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_6_20 : UpperBound 6 20 53 :=
  upperBound_of_no_avoiding (r:=5) (b:=19) (by decide) (by decide) excludeM6S20N53

#print axioms upper_6_20

end BookExtension.Flags
