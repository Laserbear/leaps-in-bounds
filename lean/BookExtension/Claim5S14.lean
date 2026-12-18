import BookExtension.DensityM5S14N39

/-! The proof statement uses only Mathlib definitions. The last example
checks definitional equality with the registry statement. -/
namespace BookExtension.Claims

theorem upper_5_14 :
    ∀ G : SimpleGraph (Fin 39),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 39), t.card = 5 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 39), t.card = 14 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Flags.upper_5_14

example : LeapsInBounds.BookRamsey.UpperBound 5 14 39 ↔
    ∀ G : SimpleGraph (Fin 39),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 39), t.card = 5 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 39), t.card = 14 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := Iff.rfl

#print axioms upper_5_14
end BookExtension.Claims
