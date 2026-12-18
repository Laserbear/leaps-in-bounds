import BookExtension.Families
import BookExtension.QuadraticUniform
import BookExtension.QuadraticNine
import BookExtension.QuadraticHalf
import BookExtension.QuadraticEight
import BookExtension.QuadraticRatio

/-! Five sufficient conditions for the balanced bipartite lower bound to be sharp.
All comparisons are integral, including the last two rational slopes. -/
namespace BookExtension
open LeapsInBounds.BookRamsey

theorem ranges (m s : ℕ) (hm : 1 ≤ m)
    (h : 10*m ≤ s ∨ 9*m+8 ≤ s ∨ 17*m+27 ≤ 2*s ∨ 8*m+34 ≤ s ∨ 71*m+487 ≤ 9*s) :
    IsLeast {n : ℕ | ∀ G : SimpleGraph (Fin n), HasBook G m ∨ HasBook Gᶜ s} (2*s+3) := by
  apply equality hm
  rcases h with h | h | h | h | h
  · exact Flags.upperUniform m s (by omega) (by omega)
  · exact Flags.upperNine m s (by omega) (by omega)
  · exact Flags.upperHalf m s (by omega) (by omega)
  · exact Flags.upperEight m s (by omega) (by omega)
  · exact Flags.upperRatio m s (by omega) (by omega)

#print axioms ranges
end BookExtension
