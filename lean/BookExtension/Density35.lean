import BookExtension.Lower
import BookExtension.Density35Part0
import BookExtension.Density35Part1
import BookExtension.Density35Part2
import BookExtension.Density35Part3
import BookExtension.Density35Part4
import BookExtension.Density35Part5
import BookExtension.Density35Part6
import BookExtension.Density35Part7
import BookExtension.Density35Part8
import BookExtension.Density35Part9
import BookExtension.Density35Part10
import BookExtension.Density35Part11
import BookExtension.Density35Part12
import BookExtension.Density35Part13
import BookExtension.Density35Part14
import BookExtension.Density35Part15
import BookExtension.Density35Part16
import BookExtension.Density35Part17
import BookExtension.Density35Part18
import BookExtension.Density35Part19
import BookExtension.Density35Part20
import BookExtension.Density35Part21
import BookExtension.Density35Part22
import BookExtension.Density35Part23
import BookExtension.Density35Part24
import BookExtension.Density35Part25
import BookExtension.Density35Part26
import BookExtension.Density35Part27
import BookExtension.Density35Part28
import BookExtension.Density35Part29
import BookExtension.Density35Part30
import BookExtension.Density35Part31
import BookExtension.Density35Part32
import BookExtension.Density35Part33
import BookExtension.Density35Part34
import BookExtension.Density35Part35
import BookExtension.Density35Part36
import BookExtension.Density35Part37

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey
theorem exclude35 (A : Mat 35) (h : Avoiding 1 15 A) : False := by
  have all : Nonpos (freq A 8 S2_8) (plus (plus (plus (plus (plus packet35_0 packet35_1) (plus packet35_2 packet35_3)) (plus (plus packet35_4 packet35_5) (plus packet35_6 (plus packet35_7 packet35_8)))) (plus (plus (plus packet35_9 packet35_10) (plus packet35_11 (plus packet35_12 packet35_13))) (plus (plus packet35_14 packet35_15) (plus packet35_16 (plus packet35_17 packet35_18))))) (plus (plus (plus (plus packet35_19 packet35_20) (plus packet35_21 packet35_22)) (plus (plus packet35_23 packet35_24) (plus packet35_25 (plus packet35_26 packet35_27)))) (plus (plus (plus packet35_28 packet35_29) (plus packet35_30 (plus packet35_31 packet35_32))) (plus (plus packet35_33 packet35_34) (plus packet35_35 (plus packet35_36 packet35_37)))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_0 h)
    (neg35_1 h))
    (Nonpos.plus (neg35_2 h)
    (neg35_3 h)))
    (Nonpos.plus (Nonpos.plus (neg35_4 h)
    (neg35_5 h))
    (Nonpos.plus (neg35_6 h)
    (Nonpos.plus (neg35_7 h)
    (neg35_8 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_9 h)
    (neg35_10 h))
    (Nonpos.plus (neg35_11 h)
    (Nonpos.plus (neg35_12 h)
    (neg35_13 h))))
    (Nonpos.plus (Nonpos.plus (neg35_14 h)
    (neg35_15 h))
    (Nonpos.plus (neg35_16 h)
    (Nonpos.plus (neg35_17 h)
    (neg35_18 h))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_19 h)
    (neg35_20 h))
    (Nonpos.plus (neg35_21 h)
    (neg35_22 h)))
    (Nonpos.plus (Nonpos.plus (neg35_23 h)
    (neg35_24 h))
    (Nonpos.plus (neg35_25 h)
    (Nonpos.plus (neg35_26 h)
    (neg35_27 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (neg35_28 h)
    (neg35_29 h))
    (Nonpos.plus (neg35_30 h)
    (Nonpos.plus (neg35_31 h)
    (neg35_32 h))))
    (Nonpos.plus (Nonpos.plus (neg35_33 h)
    (neg35_34 h))
    (Nonpos.plus (neg35_35 h)
    (Nonpos.plus (neg35_36 h)
    (neg35_37 h)))))))
  obtain ⟨i,hi,hp⟩ := witnessed2_8 h (by decide)
  apply conclude (n:=S2_8.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_2_16 : UpperBound 2 16 35 :=
  upperBound_of_no_avoiding (r:=1) (b:=15) (by decide) (by decide) exclude35

#print axioms upper_2_16

theorem exact_2_16 : LowerBound 2 16 35 ∧ UpperBound 2 16 35 :=
  ⟨familyLower 16 (by decide), upper_2_16⟩
#print axioms exact_2_16

end BookExtension.Flags
