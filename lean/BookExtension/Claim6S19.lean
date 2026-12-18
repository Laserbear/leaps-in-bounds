import BookExtension.DensityM6S19N51

/-! The proof statement uses only Mathlib definitions. The last example
checks definitional equality with the registry statement. -/
namespace BookExtension.Claims

theorem upper_6_19 :
    ∀ G : SimpleGraph (Fin 51),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 51), t.card = 6 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 51), t.card = 19 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Flags.upper_6_19

example : LeapsInBounds.BookRamsey.UpperBound 6 19 51 ↔
    ∀ G : SimpleGraph (Fin 51),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 51), t.card = 6 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 51), t.card = 19 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := Iff.rfl

#print axioms upper_6_19
end BookExtension.Claims
