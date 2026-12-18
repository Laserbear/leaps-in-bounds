import BookMiddle
import BookTail
import FamilyLower
import Upper45

/-!
For every s ≥ 21, the least order forcing a red three-page book or a
blue s-page book is 2s+3. Lower and upper bound use the registry's
simple graph statements.
-/
namespace BookAudit
open LeapsInBounds.BookRamsey

theorem familyUpper (s : ℕ) (hs : 21 ≤ s) : UpperBound 3 s (2*s+3) := by
  by_cases h0 : s = 21
  · subst s
    exact At45.upper21
  by_cases h : s ≤ 46
  · exact Middle.upper s (by omega) h
  · exact Tail.upper s (by omega)

theorem familyExact (s : ℕ) (hs : 21 ≤ s) :
    LowerBound 3 s (2*s+3) ∧ UpperBound 3 s (2*s+3) :=
  ⟨familyLower s,familyUpper s hs⟩

theorem familyLeast (s : ℕ) (hs : 21 ≤ s) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G 3 ∨ HasBook Gᶜ s} (2*s+3) :=
  ⟨familyUpper s hs,fun _ h => LowerBound.le_of_upperBound (familyLower s) h⟩

#print axioms familyUpper
#print axioms familyExact
#print axioms familyLeast

end BookAudit
