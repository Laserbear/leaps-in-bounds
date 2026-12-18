import BookExtension.GraphCheck

/-! Royle and Holt, doi.org/10.5281/zenodo.4010122, alltrans33_k=12.gz, line 663. -/
namespace BookExtension.Witness
open LeapsInBounds.BookRamsey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rowsVT33D12L663 : List ℕ := [
    8190, 6920085509, 1669840899, 5690635777, 8066186241, 1851796225,
    970461953, 2276986113, 5712953569, 6618841193, 5050302617, 3640869041,
    3053863001, 528531514, 7164934404, 4110952196, 5214572036, 5597829636,
    3672118532, 6341951698, 3967893706, 7273316522, 7633961074, 3613652,
    6483148, 5075628, 5485986, 1994338, 2996554, 3789940,
    6195516, 7658130, 7030554]

theorem lower_4_14 : LowerBound 4 14 34 :=
  GraphCheck.sound (n:=33) (r:=4) (s:=14) rowsVT33D12L663 (by decide +kernel)
#print axioms lower_4_14

end BookExtension.Witness
