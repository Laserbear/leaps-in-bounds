import BookExtension.GraphCheck

/-! Royle and Holt, doi.org/10.5281/zenodo.4010122, alltrans32_k=12.gz, line 27919. -/
namespace BookExtension.Witness
open LeapsInBounds.BookRamsey
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rowsVT32D12L27919 : List ℕ := [
    8190, 2834628929, 3315270177, 2473459857, 1922156553, 1550086149,
    789226499, 3960550409, 3591002115, 3122957317, 1373717185, 231482129,
    600998305, 2459764960, 2838168880, 3296072272, 105276566, 411423052,
    1627630122, 1617979724, 422097046, 110675498, 2550766634, 3760339990,
    2249481292, 1226912600, 824281572, 1112689378, 609363768, 344740562,
    176981428, 29418382]

theorem lower_4_13 : LowerBound 4 13 33 :=
  GraphCheck.sound (n:=32) (r:=4) (s:=13) rowsVT32D12L27919 (by decide +kernel)
#print axioms lower_4_13

end BookExtension.Witness
