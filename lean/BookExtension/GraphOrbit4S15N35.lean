import BookExtension.GraphCheck

/-! Tabu search with simultaneous cyclic shifts on blocks [10, 10, 10, 5]. -/
namespace BookExtension.Witness
open LeapsInBounds.BookRamsey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rowsOrbit4S15N35 : List ℕ := [
    15151317252, 30302634504, 27318223889, 21349403682, 8340117572, 15606494344,
    30139247888, 26992499232, 20699000897, 8112005250, 5461098604, 10922197208,
    21844394416, 10402792288, 19731842753, 6176640387, 11279539974, 21486385677,
    9686773787, 19373547574, 1789083761, 2505474274, 5010948548, 8948156296,
    17895264017, 1431837219, 2862625863, 4652558478, 9305116956, 17537540664,
    34908060, 69815097, 138581619, 277162215, 554324430]

theorem lower_4_15 : LowerBound 4 15 36 :=
  GraphCheck.sound (n:=35) (r:=4) (s:=15) rowsOrbit4S15N35 (by decide +kernel)
#print axioms lower_4_15

end BookExtension.Witness
