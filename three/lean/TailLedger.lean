import TailBounds
import SeriesTriangles
import Bare

/-! A bare edge has no red page. Its extra endpoint charges sum to a
degree term. The absence of bare four-cycles pays for the quadratic
correction in the vertex inequality. -/
namespace BookAudit.Tail
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {b : ℤ} {A : Cubic.Mat N}

def extra (A : Cubic.Mat N) (i j : Fin N) : ℤ :=
  ind (Bare.bare A i) j * P N (deg A i)

def term (A : Cubic.Mat N) (i j : Fin N) : ℤ :=
  if i=j then 0 else
    cost N (deg A i) (deg A j) (common A i j) (A i j) - extra A i j - extra A j i

def pay (A : Cubic.Mat N) (i j : Fin N) : ℤ :=
  (if i=j then 0 else fee N (deg A i) (deg A j) (common A i j) (A i j)) + extra A i j

def budget (A : Cubic.Mat N) (i : Fin N) : ℤ :=
  vertex N (deg A i) + Bare.count A i * P N (deg A i)

theorem pay_sum (h : Avoiding 2 b A) (i : Fin N) :
    (∑ j, pay A i j) + Cubic.diag (form N) N (deg A i) = budget A i := by
  let x := deg A i
  have loop : common A i i = deg A i := by
    rw [Diamond.cross h]
    exact sum_congr rfl fun k _ => by rcases h.binary i k with e|e <;> simp [e]
  have pt (j : Fin N) : pay A i j =
      B N x + A i j * (R N x - B N x) +
      T N x * (common A i j - (A i j * deg A j - A i j)) -
      (if j = i then B N x + T N x * x else 0) + extra A i j := by
    by_cases e : i=j
    · subst j
      simp [pay,h.loopless,loop,x]
    unfold pay fee
    rw [ite_eq_right e,ite_eq_right (Ne.symm e)]
    rcases h.binary i j with a|a <;> simp [a,x]
  have d : (∑ j, A i j) = deg A i := rfl
  simp only [pt,extra,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,
    sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    common_row_sum,d,sum_ind,budget,vertex,Bare.count,x]
  ring

theorem ledger (h : Avoiding 2 b A) :
    0 ≤ (∑ i, ∑ j, term A i j) + 2 * (∑ i, budget A i) := by
  let G := fun i j => if i=j then Cubic.diag (form N) N (deg A i)
    else Cubic.entry (form N) N (deg A i) (deg A j) (common A i j) (A i j)
  have pos : 0 ≤ ∑ i, ∑ j, G i j := Cubic.nonneg (form N) h
  have pt (i j : Fin N) : term A i j =
      2 * G i j - pay A i j - pay A j i -
      (if j=i then 2 * Cubic.diag (form N) N (deg A i) else 0) := by
    by_cases e : i=j
    · subst j; simp [term,pay,G,extra,ind,h.loopless]
    simp only [term,pay,G,cost,ite_eq_right e,ite_eq_right (Ne.symm e),
      Diamond.comm h j i,h.symm j i,sub_zero]
    ring
  have row (i : Fin N) : (∑ j, pay A i j) =
      budget A i - Cubic.diag (form N) N (deg A i) :=
    eq_sub_of_add_eq (pay_sum h i)
  have backwards : (∑ i, ∑ j, pay A j i) = ∑ i, ∑ j, pay A i j := sum_comm
  simp only [pt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum]
  rw [backwards]
  simp only [row,sum_sub_distrib]
  linarith only [pos]

theorem negative (h : Avoiding 2 b A) (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5) :
    (∑ i, budget A i) < 0 := by
  have : NeZero N := ⟨by omega⟩
  have vertex_neg (i : Fin N) :
      budget A i + ((N:ℤ)-1-Bare.count A i*(Bare.count A i-1))*H N < 0 := by
    have ct := card_le_card (show Bare.bare A i ⊆ redNeighbors A i from filter_subset _ _)
    have dt := card_redNeighbors h i
    exact vertex_bound hn eq (show 0 ≤ Bare.count A i by unfold Bare.count; omega)
      (show Bare.count A i ≤ deg A i by unfold Bare.count; omega)
      (Series.max_degree h (by omega) i)
  have neg := sum_neg (s:=univ) (fun i _ => vertex_neg i) univ_nonempty
  have bound := (Bare.total_paths h (by omega)).trans (sum_le_sum (s:=univ)
    (g:=fun _ => (N:ℤ)-1) (fun i _ => by unfold Bare.allowance; split <;> omega))
  have h0 : 0 ≤ H N := by unfold H; positivity
  have tot := mul_le_mul_of_nonneg_right bound h0
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib] at neg
  linarith only [neg,tot]

end BookAudit.Tail
