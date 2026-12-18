import BookExtension.Lower
import BookExtension.RayTen
import BookExtension.RayTwo
import BookExtension.Moment2S15N33
import BookExtension.Density35
import BookExtension.Density37
import BookExtension.Density39

/-! Numerical book sizes indicate the number of pages. -/
namespace BookExtension
open LeapsInBounds.BookRamsey

theorem equality {m s : ℕ} (hm : 1 ≤ m) (ub : UpperBound m s (2*s+3)) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G m ∨ HasBook Gᶜ s} (2*s+3) :=
  ⟨ub, fun _ h => LowerBound.le_of_upperBound (familyLower s hm) h⟩

/-- Uniform explicit sufficient condition, for all red book sizes. -/
theorem tenLeast (m s : ℕ) (hm : 1 ≤ m) (hs : 10*m+3 ≤ s) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G m ∨ HasBook Gᶜ s} (2*s+3) :=
  equality hm (Flags.upperTen m s (by omega) (by omega))

theorem upperTwo (s : ℕ) (hs : 15 ≤ s) : UpperBound 2 s (2*s+3) := by
  by_cases ge : 19 ≤ s
  · exact Flags.upperTwo 2 s ge (by omega)
  have alt : s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 := by omega
  rcases alt with rfl|rfl|rfl|rfl
  · exact Flags.upper_2_15
  · exact Flags.upper_2_16
  · exact Flags.upper_2_17
  · exact Flags.upper_2_18

/-- The red diamond against every blue book with at least fifteen pages. -/
theorem twoLeast (s : ℕ) (hs : 15 ≤ s) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G 2 ∨ HasBook Gᶜ s} (2*s+3) :=
  equality (by decide) (upperTwo s hs)

#print axioms tenLeast
#print axioms twoLeast
end BookExtension
