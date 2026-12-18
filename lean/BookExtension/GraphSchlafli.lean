import BookExtension.GraphCheck

/-! The 27 lines on a smooth cubic surface, intersection graph. -/
namespace BookExtension.Witness
open LeapsInBounds.BookRamsey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rowsSchlafli : List ℕ := [
    130944, 1974080, 14823104, 52710848, 88640448, 110168000,
    127038, 1970237, 14819387, 52707383, 88637487, 110166047,
    132120771, 119275845, 81396297, 45483089, 23988321, 117555590,
    79798922, 44131474, 23128226, 68784908, 34952468, 17619236,
    9647640, 4897320, 2522160]

theorem lower_2_12 : LowerBound 2 12 28 :=
  GraphCheck.sound (n:=27) (r:=2) (s:=12) rowsSchlafli (by decide +kernel)
#print axioms lower_2_12

end BookExtension.Witness
