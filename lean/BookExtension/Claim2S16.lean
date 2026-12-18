import BookExtension.Density35

/-! The proof statement uses only Mathlib definitions. The last example
checks definitional equality with the registry statement. -/
namespace BookExtension.Claims

theorem upper_2_16 :
    ∀ G : SimpleGraph (Fin 35),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 35), t.card = 2 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 35), t.card = 16 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Flags.upper_2_16

example : LeapsInBounds.BookRamsey.UpperBound 2 16 35 ↔
    ∀ G : SimpleGraph (Fin 35),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 35), t.card = 2 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 35), t.card = 16 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := Iff.rfl

#print axioms upper_2_16
end BookExtension.Claims
