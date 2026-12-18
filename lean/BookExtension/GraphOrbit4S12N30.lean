import BookExtension.GraphCheck

/-! Tabu search with simultaneous cyclic shifts on blocks [15, 15]. -/
namespace BookExtension.Witness
open LeapsInBounds.BookRamsey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rowsOrbit4S12N30 : List ℕ := [
    297157186, 594281605, 114854154, 229708308, 459416616, 918833232,
    763924641, 454140226, 908280452, 742819081, 411929106, 823858212,
    574007368, 74305680, 148578593, 281163460, 562326920, 50912017,
    101791267, 203582534, 407132301, 814231835, 554754614, 35767405,
    71502043, 143004086, 286008172, 572016344, 70290865, 140581730]

theorem lower_4_12 : LowerBound 4 12 31 :=
  GraphCheck.sound (n:=30) (r:=4) (s:=12) rowsOrbit4S12N30 (by decide +kernel)
#print axioms lower_4_12

end BookExtension.Witness
