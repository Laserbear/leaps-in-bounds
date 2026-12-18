import BookExtension.Spines
open LeapsInBounds.BookRamsey
namespace BookExtension
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem upper_4_12 : UpperBound 4 12 33 :=
  checkedSpines (r:=3) (b:=11) 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_12

theorem upper_4_13 : UpperBound 4 13 35 :=
  checkedSpines (r:=3) (b:=12) 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_13

theorem upper_4_14 : UpperBound 4 14 37 :=
  checkedSpines (r:=3) (b:=13) 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_14

theorem upper_4_15 : UpperBound 4 15 39 :=
  checkedSpines (r:=3) (b:=14) 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_15

theorem upper_4_16 : UpperBound 4 16 41 :=
  checkedSpines (r:=3) (b:=15) 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_16

theorem upper_4_17 : UpperBound 4 17 42 :=
  checkedSpines (r:=3) (b:=16) 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_17

theorem upper_4_18 : UpperBound 4 18 44 :=
  checkedSpines (r:=3) (b:=17) 8 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_18

theorem upper_4_19 : UpperBound 4 19 46 :=
  checkedSpines (r:=3) (b:=18) 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_19

theorem upper_4_20 : UpperBound 4 20 48 :=
  checkedSpines (r:=3) (b:=19) 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_4_20

theorem upper_5_17 : UpperBound 5 17 46 :=
  checkedSpines (r:=4) (b:=16) 20 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_5_17

theorem upper_5_18 : UpperBound 5 18 47 :=
  checkedSpines (r:=4) (b:=17) 22 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_5_18

theorem upper_5_19 : UpperBound 5 19 49 :=
  checkedSpines (r:=4) (b:=18) 19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_5_19

theorem upper_5_20 : UpperBound 5 20 51 :=
  checkedSpines (r:=4) (b:=19) 16 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_5_20

theorem upper_6_19 : UpperBound 6 19 52 :=
  checkedSpines (r:=5) (b:=18) 40 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_6_19

theorem upper_6_20 : UpperBound 6 20 54 :=
  checkedSpines (r:=5) (b:=19) 47 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_6_20

theorem upper_7_20 : UpperBound 7 20 56 :=
  checkedSpines (r:=6) (b:=19) 148 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms upper_7_20

end BookExtension
