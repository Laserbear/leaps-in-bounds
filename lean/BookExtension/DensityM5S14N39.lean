import BookExtension.Lower
import BookExtension.DensityM5S14N39Part0
import BookExtension.DensityM5S14N39Part1
import BookExtension.DensityM5S14N39Part2
import BookExtension.DensityM5S14N39Part3
import BookExtension.DensityM5S14N39Part4
import BookExtension.DensityM5S14N39Part5
import BookExtension.DensityM5S14N39Part6
import BookExtension.DensityM5S14N39Part7
import BookExtension.DensityM5S14N39Part8
import BookExtension.DensityM5S14N39Part9
import BookExtension.DensityM5S14N39Part10
import BookExtension.DensityM5S14N39Part11
import BookExtension.DensityM5S14N39Part12
import BookExtension.DensityM5S14N39Part13
import BookExtension.DensityM5S14N39Part14
import BookExtension.DensityM5S14N39Part15
import BookExtension.DensityM5S14N39Part16
import BookExtension.DensityM5S14N39Part17
import BookExtension.DensityM5S14N39Part18
import BookExtension.DensityM5S14N39Part19
import BookExtension.DensityM5S14N39Part20
import BookExtension.DensityM5S14N39Part21

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem excludeM5S14N39 (A : Mat 39) (h : Avoiding 4 13 A) : False := by
  have all : Nonpos (freq A 7 S5_7) (plus (plus (plus (plus packetM5S14N39_0 packetM5S14N39_1) (plus packetM5S14N39_2 (plus packetM5S14N39_3 packetM5S14N39_4))) (plus (plus packetM5S14N39_5 (plus packetM5S14N39_6 packetM5S14N39_7)) (plus packetM5S14N39_8 (plus packetM5S14N39_9 packetM5S14N39_10)))) (plus (plus (plus packetM5S14N39_11 packetM5S14N39_12) (plus packetM5S14N39_13 (plus packetM5S14N39_14 packetM5S14N39_15))) (plus (plus packetM5S14N39_16 (plus packetM5S14N39_17 packetM5S14N39_18)) (plus packetM5S14N39_19 (plus packetM5S14N39_20 packetM5S14N39_21))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (negM5S14N39_0 h)
    (negM5S14N39_1 h))
    (Nonpos.plus (negM5S14N39_2 h)
    (Nonpos.plus (negM5S14N39_3 h)
    (negM5S14N39_4 h))))
    (Nonpos.plus (Nonpos.plus (negM5S14N39_5 h)
    (Nonpos.plus (negM5S14N39_6 h)
    (negM5S14N39_7 h)))
    (Nonpos.plus (negM5S14N39_8 h)
    (Nonpos.plus (negM5S14N39_9 h)
    (negM5S14N39_10 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (negM5S14N39_11 h)
    (negM5S14N39_12 h))
    (Nonpos.plus (negM5S14N39_13 h)
    (Nonpos.plus (negM5S14N39_14 h)
    (negM5S14N39_15 h))))
    (Nonpos.plus (Nonpos.plus (negM5S14N39_16 h)
    (Nonpos.plus (negM5S14N39_17 h)
    (negM5S14N39_18 h)))
    (Nonpos.plus (negM5S14N39_19 h)
    (Nonpos.plus (negM5S14N39_20 h)
    (negM5S14N39_21 h))))))
  obtain ⟨i,hi,hp⟩ := witnessed5_7 h (by decide)
  apply conclude (n:=S5_7.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_5_14 : UpperBound 5 14 39 :=
  upperBound_of_no_avoiding (r:=4) (b:=13) (by decide) (by decide) excludeM5S14N39

#print axioms upper_5_14

end BookExtension.Flags
