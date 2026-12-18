import Ring45
import Words38

/-! Encode a periodic adjacency row as an integer and check the
three local restrictions at every position by kernel reduction. -/
namespace BookAudit.At45
open LeapsInBounds.Proofs.BookRamseyWeighted
open Finset

open BookAudit.At38 (Row digit bit encode rule legal)

namespace Tour
variable {A : Mat} {x y : V} {n : ℕ} (s : Tour A x n)

def row (j : ℕ) (y : V) : Row := fun i => A (s.v (j+i)) y

theorem periodic (hn : 0 < n) (j i : ℕ) : s.v (j+(i%n)) = s.v (j+i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases l : i < n
    · rw [Nat.mod_eq_of_lt l]
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ i),ih (i-n) (by omega),
      ← s.period (j+(i-n)),show j+(i-n)+n=j+i by omega]

theorem row_valid (hn : 0 < n) (j : ℕ) (hy : y ∈ pool A x) :
    ∃ k ∈ legal n, s.row j y = bit n k := by
  obtain ⟨k,hk,ek⟩ := encode n (s.row j y) (fun i => s.h.binary _ _)
  have eq : s.row j y = bit n k := by
    funext i
    rw [bit,← ek (i%n) (Nat.mod_lt i hn)]
    unfold row
    rw [s.periodic hn]
  refine ⟨k,?_,eq⟩
  rw [legal,List.mem_filter,← eq]
  refine ⟨List.mem_range.mpr hk,List.all_eq_true.mpr ?_⟩
  intro i _
  unfold rule
  apply decide_eq_true
  simp only [row,← Nat.add_assoc]
  exact ⟨fun e => s.flank (j+i) hy e.1 e.2,s.triple (j+i) hy,
    s.trail (j+i) hy⟩

theorem use_row (hn : 0 < n) (j : ℕ) (hy : y ∈ pool A x) (P : Row → Prop)
    (test : ∀ k ∈ legal n, P (bit n k)) : P (s.row j y) := by
  obtain ⟨k,hk,eq⟩ := s.row_valid hn j hy
  rw [eq]
  exact test k hk

theorem use_w (hn : 0 < n) (j : ℕ) (P : Row → Prop)
    (test : ∀ k ∈ legal n, bit n k 0 = 1 → bit n k 1 = 1 → P (bit n k)) :
    P (s.row j (s.w j)) := by
  have a : s.row j (s.w j) 0 = 1 := (s.ws j).xp
  have b : s.row j (s.w j) 1 = 1 := (s.ws j).ip
  obtain ⟨k,hk,eq⟩ := s.row_valid hn j (s.wp j)
  rw [eq] at a b ⊢
  exact test k hk a b

end Tour
end BookAudit.At45
