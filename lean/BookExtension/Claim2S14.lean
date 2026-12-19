import BookExtension.Moment2S14N31

/-! The proof statement uses only Mathlib definitions. The last example
checks definitional equality with the registry statement. -/
namespace BookExtension.Claims

theorem upper_2_14 :
    ∀ G : SimpleGraph (Fin 31),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 31), t.card = 2 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 31), t.card = 14 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  Flags.upper_2_14

example : LeapsInBounds.BookRamsey.UpperBound 2 14 31 ↔
    ∀ G : SimpleGraph (Fin 31),
      (∃ u v, G.Adj u v ∧ ∃ t : Finset (Fin 31), t.card = 2 ∧
        ∀ w ∈ t, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ t : Finset (Fin 31), t.card = 14 ∧
        ∀ w ∈ t, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := Iff.rfl

#print axioms upper_2_14
end BookExtension.Claims
