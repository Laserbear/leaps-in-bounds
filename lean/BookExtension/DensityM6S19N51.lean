import BookExtension.Lower
import BookExtension.DensityM6S19N51Part0
import BookExtension.DensityM6S19N51Part1
import BookExtension.DensityM6S19N51Part2
import BookExtension.DensityM6S19N51Part3
import BookExtension.DensityM6S19N51Part4
import BookExtension.DensityM6S19N51Part5
import BookExtension.DensityM6S19N51Part6
import BookExtension.DensityM6S19N51Part7
import BookExtension.DensityM6S19N51Part8
import BookExtension.DensityM6S19N51Part9
import BookExtension.DensityM6S19N51Part10
import BookExtension.DensityM6S19N51Part11
import BookExtension.DensityM6S19N51Part12
import BookExtension.DensityM6S19N51Part13
import BookExtension.DensityM6S19N51Part14
import BookExtension.DensityM6S19N51Part15
import BookExtension.DensityM6S19N51Part16
import BookExtension.DensityM6S19N51Part17
import BookExtension.DensityM6S19N51Part18
import BookExtension.DensityM6S19N51Part19
import BookExtension.DensityM6S19N51Part20
import BookExtension.DensityM6S19N51Part21
import BookExtension.DensityM6S19N51Part22

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM6S19N51 (A : Mat 51) (h : Avoiding 5 18 A) : False := by
  have all : Nonpos (freq A 7 S6_7) (plus (plus (plus (plus packetM6S19N51_0 packetM6S19N51_1) (plus packetM6S19N51_2 (plus packetM6S19N51_3 packetM6S19N51_4))) (plus (plus packetM6S19N51_5 (plus packetM6S19N51_6 packetM6S19N51_7)) (plus packetM6S19N51_8 (plus packetM6S19N51_9 packetM6S19N51_10)))) (plus (plus (plus packetM6S19N51_11 (plus packetM6S19N51_12 packetM6S19N51_13)) (plus packetM6S19N51_14 (plus packetM6S19N51_15 packetM6S19N51_16))) (plus (plus packetM6S19N51_17 (plus packetM6S19N51_18 packetM6S19N51_19)) (plus packetM6S19N51_20 (plus packetM6S19N51_21 packetM6S19N51_22))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (negM6S19N51_0 h)
    (negM6S19N51_1 h))
    (Nonpos.plus (negM6S19N51_2 h)
    (Nonpos.plus (negM6S19N51_3 h)
    (negM6S19N51_4 h))))
    (Nonpos.plus (Nonpos.plus (negM6S19N51_5 h)
    (Nonpos.plus (negM6S19N51_6 h)
    (negM6S19N51_7 h)))
    (Nonpos.plus (negM6S19N51_8 h)
    (Nonpos.plus (negM6S19N51_9 h)
    (negM6S19N51_10 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (negM6S19N51_11 h)
    (Nonpos.plus (negM6S19N51_12 h)
    (negM6S19N51_13 h)))
    (Nonpos.plus (negM6S19N51_14 h)
    (Nonpos.plus (negM6S19N51_15 h)
    (negM6S19N51_16 h))))
    (Nonpos.plus (Nonpos.plus (negM6S19N51_17 h)
    (Nonpos.plus (negM6S19N51_18 h)
    (negM6S19N51_19 h)))
    (Nonpos.plus (negM6S19N51_20 h)
    (Nonpos.plus (negM6S19N51_21 h)
    (negM6S19N51_22 h))))))
  obtain ⟨i,hi,hp⟩ := witnessed6_7 h (by decide)
  apply conclude (n:=S6_7.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_6_19 : UpperBound 6 19 51 :=
  upperBound_of_no_avoiding (r:=5) (b:=18) (by decide) (by decide) excludeM6S19N51

#print axioms upper_6_19

end BookExtension.Flags
