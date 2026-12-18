import BookExtension.GapFour
import BookExtension.GraphOrbit9S12N42
import BookExtension.GraphOrbit9S13N44
import BookExtension.GraphOrbit10S13N46
import BookExtension.GapThreeInstances

/-! The three explicit graph witnesses meet the corresponding upper bounds. -/
namespace BookExtension
open LeapsInBounds.BookRamsey

def Exact (m s n : ℕ) : Prop :=
  IsLeast {q : ℕ | ∀ G : SimpleGraph (Fin q), HasBook G m ∨ HasBook Gᶜ s} n

theorem exact_of_bounds {m s n : ℕ} (l : LowerBound m s n) (h : UpperBound m s n) :
    Exact m s n := ⟨h,fun _ g => LowerBound.le_of_upperBound l g⟩

theorem exact_9_12 : Exact 9 12 43 := exact_of_bounds Witness.lower_9_12 upper_9_12
theorem exact_9_13 : Exact 9 13 45 := exact_of_bounds Witness.lower_9_13 upper_9_13
theorem exact_10_13 : Exact 10 13 47 := exact_of_bounds Witness.lower_10_13 upper_10_13

#print axioms exact_9_12
#print axioms exact_9_13
#print axioms exact_10_13
end BookExtension
