import BookExtension.Lower
import BookExtension.Moment2S14N31Short0
import BookExtension.Moment2S14N31Short1
import BookExtension.Moment2S14N31Short2
import BookExtension.Moment2S14N31Short3
import BookExtension.Moment2S14N31Short4
import BookExtension.Moment2S14N31Short5
import BookExtension.Moment2S14N31Short6
import BookExtension.Moment2S14N31Short7
import BookExtension.Moment2S14N31Short8
import BookExtension.Moment2S14N31Short9
import BookExtension.Moment2S14N31Short10
import BookExtension.Moment2S14N31Short11
import BookExtension.Moment2S14N31Short12
import BookExtension.Moment2S14N31Short13
import BookExtension.Moment2S14N31Short14
import BookExtension.Moment2S14N31Short15
import BookExtension.Moment2S14N31Short16
import BookExtension.Moment2S14N31Short17
import BookExtension.Moment2S14N31Short18
import BookExtension.Moment2S14N31Short19
import BookExtension.Moment2S14N31Short20
import BookExtension.Moment2S14N31Short21
import BookExtension.Moment2S14N31Short22
import BookExtension.Moment2S14N31Short23
import BookExtension.Moment2S14N31Short24
import BookExtension.Moment2S14N31Short25
import BookExtension.Moment2S14N31Short26
import BookExtension.Moment2S14N31Short27
import BookExtension.Moment2S14N31Loc0
import BookExtension.Moment2S14N31Loc1
import BookExtension.Moment2S14N31Loc2
import BookExtension.Moment2S14N31Loc3
import BookExtension.Moment2S14N31Loc4
import BookExtension.Moment2S14N31Loc5
import BookExtension.Moment2S14N31Loc6
import BookExtension.Moment2S14N31Loc7
import BookExtension.Moment2S14N31Loc8
import BookExtension.Moment2S14N31Loc9
import BookExtension.Moment2S14N31Loc10
import BookExtension.Moment2S14N31Loc11
import BookExtension.Moment2S14N31Loc12
import BookExtension.Moment2S14N31Loc13
import BookExtension.Moment2S14N31Loc14
import BookExtension.Moment2S14N31Loc15
import BookExtension.Moment2S14N31Loc16
import BookExtension.Moment2S14N31Loc17
import BookExtension.Moment2S14N31Loc18
import BookExtension.Moment2S14N31Loc19
import BookExtension.Moment2S14N31Loc20
import BookExtension.Moment2S14N31Loc21
import BookExtension.Moment2S14N31Pair0
import BookExtension.Moment2S14N31Pair1
import BookExtension.Moment2S14N31Pair2
import BookExtension.Moment2S14N31Pair3
import BookExtension.Moment2S14N31Pair4
import BookExtension.Moment2S14N31Pair5
import BookExtension.Moment2S14N31Pair6
import BookExtension.Moment2S14N31Pair7
import BookExtension.Moment2S14N31Pair8

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeM2S14N31 (A : Mat 31) (h : Avoiding 1 13 A) : False := by
  have all : Nonpos (freq A 8 S2_8) (plus (plus (plus (plus (plus shortM2S14N31_0 (plus shortM2S14N31_1 shortM2S14N31_2)) (plus (plus shortM2S14N31_3 shortM2S14N31_4) (plus shortM2S14N31_5 shortM2S14N31_6))) (plus (plus shortM2S14N31_7 (plus shortM2S14N31_8 shortM2S14N31_9)) (plus (plus shortM2S14N31_10 shortM2S14N31_11) (plus shortM2S14N31_12 shortM2S14N31_13)))) (plus (plus (plus shortM2S14N31_14 (plus shortM2S14N31_15 shortM2S14N31_16)) (plus (plus shortM2S14N31_17 shortM2S14N31_18) (plus shortM2S14N31_19 shortM2S14N31_20))) (plus (plus (plus shortM2S14N31_21 shortM2S14N31_22) (plus shortM2S14N31_23 shortM2S14N31_24)) (plus (plus shortM2S14N31_25 shortM2S14N31_26) (plus shortM2S14N31_27 allM2S14N31Loc0))))) (plus (plus (plus (plus allM2S14N31Loc1 (plus allM2S14N31Loc2 allM2S14N31Loc3)) (plus (plus allM2S14N31Loc4 allM2S14N31Loc5) (plus allM2S14N31Loc6 allM2S14N31Loc7))) (plus (plus (plus allM2S14N31Loc8 allM2S14N31Loc9) (plus allM2S14N31Loc10 allM2S14N31Loc11)) (plus (plus allM2S14N31Loc12 allM2S14N31Loc13) (plus allM2S14N31Loc14 allM2S14N31Loc15)))) (plus (plus (plus allM2S14N31Loc16 (plus allM2S14N31Loc17 allM2S14N31Loc18)) (plus (plus allM2S14N31Loc19 allM2S14N31Loc20) (plus allM2S14N31Loc21 allM2S14N31Pair0))) (plus (plus (plus allM2S14N31Pair1 allM2S14N31Pair2) (plus allM2S14N31Pair3 allM2S14N31Pair4)) (plus (plus allM2S14N31Pair5 allM2S14N31Pair6) (plus allM2S14N31Pair7 allM2S14N31Pair8)))))) :=
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31_0 h)
    (Nonpos.plus (paidM2S14N31_1 h)
    (paidM2S14N31_2 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31_3 h)
    (paidM2S14N31_4 h))
    (Nonpos.plus (paidM2S14N31_5 h)
    (paidM2S14N31_6 h))))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31_7 h)
    (Nonpos.plus (paidM2S14N31_8 h)
    (paidM2S14N31_9 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31_10 h)
    (paidM2S14N31_11 h))
    (Nonpos.plus (paidM2S14N31_12 h)
    (paidM2S14N31_13 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31_14 h)
    (Nonpos.plus (paidM2S14N31_15 h)
    (paidM2S14N31_16 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31_17 h)
    (paidM2S14N31_18 h))
    (Nonpos.plus (paidM2S14N31_19 h)
    (paidM2S14N31_20 h))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31_21 h)
    (paidM2S14N31_22 h))
    (Nonpos.plus (paidM2S14N31_23 h)
    (paidM2S14N31_24 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31_25 h)
    (paidM2S14N31_26 h))
    (Nonpos.plus (paidM2S14N31_27 h)
    (paidM2S14N31Loc0 h))))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31Loc1 h)
    (Nonpos.plus (paidM2S14N31Loc2 h)
    (paidM2S14N31Loc3 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31Loc4 h)
    (paidM2S14N31Loc5 h))
    (Nonpos.plus (paidM2S14N31Loc6 h)
    (paidM2S14N31Loc7 h))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31Loc8 h)
    (paidM2S14N31Loc9 h))
    (Nonpos.plus (paidM2S14N31Loc10 h)
    (paidM2S14N31Loc11 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31Loc12 h)
    (paidM2S14N31Loc13 h))
    (Nonpos.plus (paidM2S14N31Loc14 h)
    (paidM2S14N31Loc15 h)))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31Loc16 h)
    (Nonpos.plus (paidM2S14N31Loc17 h)
    (paidM2S14N31Loc18 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31Loc19 h)
    (paidM2S14N31Loc20 h))
    (Nonpos.plus (paidM2S14N31Loc21 h)
    (paidM2S14N31Pair0 h))))
    (Nonpos.plus (Nonpos.plus (Nonpos.plus (paidM2S14N31Pair1 h)
    (paidM2S14N31Pair2 h))
    (Nonpos.plus (paidM2S14N31Pair3 h)
    (paidM2S14N31Pair4 h)))
    (Nonpos.plus (Nonpos.plus (paidM2S14N31Pair5 h)
    (paidM2S14N31Pair6 h))
    (Nonpos.plus (paidM2S14N31Pair7 h)
    (paidM2S14N31Pair8 h)))))))
  obtain ⟨i,hi,hp⟩ := witnessed2_8 h (by decide)
  apply conclude (n:=S2_8.length) all (freq_nn A _ _) (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel

theorem upper_2_14 : UpperBound 2 14 31 :=
  upperBound_of_no_avoiding (r:=1) (b:=13) (by decide) (by decide) excludeM2S14N31

#print axioms upper_2_14

theorem exact_2_14 : LowerBound 2 14 31 ∧ UpperBound 2 14 31 :=
  ⟨familyLower 14 (by decide), upper_2_14⟩

#print axioms exact_2_14

end BookExtension.Flags
