import BookExtension.Moment2S15N33

/-! The proof statement uses only Mathlib definitions. The last example
checks definitional equality with the registry statement. -/
namespace BookExtension.Claims

theorem upper_2_15 :
    ∀ G : SimpleGraph (Fin 33),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 33), t.card = 2 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 33), t.card = 15 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Flags.upper_2_15

example : LeapsInBounds.BookRamsey.UpperBound 2 15 33 ↔
    ∀ G : SimpleGraph (Fin 33),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 33), t.card = 2 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 33), t.card = 15 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := Iff.rfl

#print axioms upper_2_15
end BookExtension.Claims
