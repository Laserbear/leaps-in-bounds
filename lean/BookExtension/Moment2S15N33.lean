import BookExtension.Lower
import BookExtension.Moment2S15N33Short0
import BookExtension.Moment2S15N33Short1
import BookExtension.Moment2S15N33Short2
import BookExtension.Moment2S15N33Short3
import BookExtension.Moment2S15N33Short4
import BookExtension.Moment2S15N33Short5
import BookExtension.Moment2S15N33Short6
import BookExtension.Moment2S15N33Loc0
import BookExtension.Moment2S15N33Loc1
import BookExtension.Moment2S15N33Loc2
import BookExtension.Moment2S15N33Loc3
import BookExtension.Moment2S15N33Loc4
import BookExtension.Moment2S15N33Loc5
import BookExtension.Moment2S15N33Loc6
import BookExtension.Moment2S15N33Loc7
import BookExtension.Moment2S15N33Loc8
import BookExtension.Moment2S15N33Pair0
import BookExtension.Moment2S15N33Pair1
import BookExtension.Moment2S15N33Pair2
import BookExtension.Moment2S15N33Pair3

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeM2S15N33 (A : Mat 33) (h : Avoiding 1 14 A) : False := by
  have all : Nonpos (freq A 7 S2_7) (plus (plus (plus (plus shortM2S15N33_0 shortM2S15N33_1) (plus shortM2S15N33_2 (plus shortM2S15N33_3 shortM2S15N33_4))) (plus (plus shortM2S15N33_5 shortM2S15N33_6) (plus allM2S15N33Loc0 (plus allM2S15N33Loc1 allM2S15N33Loc2)))) (plus (plus (plus allM2S15N33Loc3 allM2S15N33Loc4) (plus allM2S15N33Loc5 (plus allM2S15N33Loc6 allM2S15N33Loc7))) (plus (plus allM2S15N33Loc8 allM2S15N33Pair0) (plus allM2S15N33Pair1 (plus allM2S15N33Pair2 allM2S15N33Pair3))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S15N33_0 h)
    (paidM2S15N33_1 h))
    (Nonpos.plus (paidM2S15N33_2 h)
    (Nonpos.plus (paidM2S15N33_3 h)
    (paidM2S15N33_4 h))))
    (Nonpos.plus (Nonpos.plus (paidM2S15N33_5 h)
    (paidM2S15N33_6 h))
    (Nonpos.plus (paidM2S15N33Loc0 h)
    (Nonpos.plus (paidM2S15N33Loc1 h)
    (paidM2S15N33Loc2 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S15N33Loc3 h)
    (paidM2S15N33Loc4 h))
    (Nonpos.plus (paidM2S15N33Loc5 h)
    (Nonpos.plus (paidM2S15N33Loc6 h)
    (paidM2S15N33Loc7 h))))
    (Nonpos.plus (Nonpos.plus (paidM2S15N33Loc8 h)
    (paidM2S15N33Pair0 h))
    (Nonpos.plus (paidM2S15N33Pair1 h)
    (Nonpos.plus (paidM2S15N33Pair2 h)
    (paidM2S15N33Pair3 h))))))
  obtain ⟨i,hi,hp⟩ := witnessed2_7 h (by decide)
  apply conclude (n:=S2_7.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_2_15 : UpperBound 2 15 33 :=
  upperBound_of_no_avoiding (r:=1) (b:=14) (by decide) (by decide) excludeM2S15N33

#print axioms upper_2_15

theorem exact_2_15 : LowerBound 2 15 33 ∧ UpperBound 2 15 33 :=
  ⟨familyLower 15 (by decide), upper_2_15⟩

#print axioms exact_2_15

end BookExtension.Flags
