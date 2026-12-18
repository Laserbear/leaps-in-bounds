import BookExtension.DensityM6S20N53

/-! The proof statement uses only Mathlib definitions. The last example
checks definitional equality with the registry statement. -/
namespace BookExtension.Claims

theorem upper_6_20 :
    ∀ G : SimpleGraph (Fin 53),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 53), t.card = 6 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 53), t.card = 20 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Flags.upper_6_20

example : LeapsInBounds.BookRamsey.UpperBound 6 20 53 ↔
    ∀ G : SimpleGraph (Fin 53),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 53), t.card = 6 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 53), t.card = 20 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := Iff.rfl

#print axioms upper_6_20
end BookExtension.Claims
