import LeapsInBounds.Statements.BookRamsey
import Mathlib.Data.List.FinRange

/-!
A reflection lemma for a graph supplied as a list of natural-number masks.
Bit j of row i means that ij is red.
The statement uses the same HasBook and LowerBound as Leaps in Bounds.
-/

namespace BookExtension.GraphCheck
open LeapsInBounds.BookRamsey

def red {n : ℕ} (rows : List ℕ) (i j : Fin n) : Bool :=
  (rows.getD i.val 0).testBit j.val

def pages {n : ℕ} (rows : List ℕ) (i j : Fin n) (col : Bool) : List (Fin n) :=
  (List.finRange n).filter fun k =>
    i != k && j != k && red rows i k == col && red rows j k == col

def check (r s n : ℕ) (rows : List ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    let c := red rows i j
    (c == red rows j i) &&
      (i == j || decide ((pages rows i j c).length < (if c then r else s)))

theorem sound {r s n : ℕ} (rows : List ℕ) (h : check r s n rows = true) :
    LowerBound r s (n + 1) := by
  have pairs (i j : Fin n) := Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i))
      j (List.mem_finRange j))
  have sym (i j : Fin n) : red rows i j = red rows j i :=
    beq_iff_eq.mp (pairs i j).1
  have cap (i j : Fin n) (hne : i ≠ j) :
      (pages rows i j (red rows i j)).length < (if red rows i j then r else s) := by
    apply of_decide_eq_true
    exact (Bool.or_eq_true _ _ |>.mp (pairs i j).2).resolve_left
      (fun hij => hne (beq_iff_eq.mp hij))
  let G : SimpleGraph (Fin n) := {
    Adj := fun i j => i ≠ j ∧ red rows i j = true
    symm := ⟨fun i j h => ⟨Ne.symm h.1, (sym j i).trans h.2⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩
  }
  have blue (i j : Fin n) (e : Gᶜ.Adj i j) : i ≠ j ∧ red rows i j = false := by
    obtain ⟨hne, hh⟩ := (SimpleGraph.compl_adj G i j).mp e
    exact ⟨hne, Bool.eq_false_iff.mpr (fun t => hh ⟨hne, t⟩)⟩
  change ∃ F : SimpleGraph (Fin n), ¬ HasBook F r ∧ ¬ HasBook Fᶜ s
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨i, j, e, t, ht, he⟩
    have hp := cap i j e.1
    rw [e.2, ite_eq_left rfl] at hp
    have sub : t ⊆ (pages rows i j true).toFinset := by
      intro k hk
      obtain ⟨⟨hi, ei⟩, ⟨hj, ej⟩⟩ := he k hk
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hi, hj, ei, ej]⟩
    exact (Nat.not_le.mpr hp) (ht ▸ (Finset.card_le_card sub).trans (List.toFinset_card_le _))
  · rintro ⟨i, j, e, t, ht, he⟩
    have hp := cap i j (blue i j e).1
    rw [(blue i j e).2, ite_eq_right (by decide)] at hp
    have sub : t ⊆ (pages rows i j false).toFinset := by
      intro k hk
      obtain ⟨hi, ei⟩ := blue i k (he k hk).1
      obtain ⟨hj, ej⟩ := blue j k (he k hk).2
      apply List.mem_toFinset.mpr
      exact List.mem_filter.mpr ⟨List.mem_finRange k, by simp [hi, hj, ei, ej]⟩
    exact (Nat.not_le.mpr hp) (ht ▸ (Finset.card_le_card sub).trans (List.toFinset_card_le _))

end BookExtension.GraphCheck
