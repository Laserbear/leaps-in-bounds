import BookFamily
import BookTwenty

/-! For every s ≥ 20, the exact book Ramsey number R(B₃,Bₛ) is 2s+3. -/
namespace BookAudit
open LeapsInBounds.BookRamsey

theorem twentyUpper (s : ℕ) (hs : 20 ≤ s) : UpperBound 3 s (2*s+3) := by
  by_cases e : s = 20
  · subst s
    exact At43.upper20
  exact familyUpper s (by omega)

theorem twentyExact (s : ℕ) (hs : 20 ≤ s) :
    LowerBound 3 s (2*s+3) ∧ UpperBound 3 s (2*s+3) :=
  ⟨familyLower s,twentyUpper s hs⟩

theorem twentyLeast (s : ℕ) (hs : 20 ≤ s) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G 3 ∨ HasBook Gᶜ s} (2*s+3) :=
  ⟨twentyUpper s hs,fun _ h => LowerBound.le_of_upperBound (familyLower s) h⟩

#print axioms twentyUpper
#print axioms twentyExact
#print axioms twentyLeast

end BookAudit
