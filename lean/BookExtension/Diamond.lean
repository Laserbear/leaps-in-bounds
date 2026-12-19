import BookExtension.Families
import BookExtension.Moment2S14N31
import BookExtension.GraphSchlafli

/-! Two-page books against large books. -/
namespace BookExtension
open LeapsInBounds.BookRamsey

theorem twoLeastOfFourteen (s : ℕ) (hs : 14 ≤ s) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G 2 ∨ HasBook Gᶜ s} (2*s+3) := by
  by_cases e : s = 14
  · subst s
    exact equality (by decide) Flags.upper_2_14
  exact twoLeast s (by omega)

/-- The Schläfli complement on 27 vertices prevents equality at twelve pages. -/
theorem twoAtTwelve : ¬ UpperBound 2 12 (2*12+3) := by
  intro h
  have := LowerBound.le_of_upperBound Witness.lower_2_12 h
  omega

#print axioms twoLeastOfFourteen
#print axioms twoAtTwelve
end BookExtension
