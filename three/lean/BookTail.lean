import TailFaces

/-! Uniform upper bound for every s ≥ 47. -/
namespace BookAudit.Tail
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem upper (s : ℕ) (hs : 47 ≤ s) : UpperBound 3 s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=2) (b:=(s:ℤ)-1) (by decide) (by omega)
  intro A h
  exact exclude h (by omega) (by omega)

#print axioms upper

end BookAudit.Tail
