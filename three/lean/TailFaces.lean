import TailLedger

/-! Charge red edges with pages to triangles. A degree shift between the
two faces of a four-clique cancels across each edge. -/
namespace BookAudit.Tail
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open LeapsInBounds.Proofs.BookRamseyGen (k4_deg)

variable {N : ℕ} {b : ℤ} {A : Cubic.Mat N} {i j k : Fin N}

def adj (N : ℕ) (x y c : ℤ) :=
  if c = 2 then U N * (2*(x+y)-(N:ℤ)-15) else 0

def sideCost (N : ℕ) (x y c : ℤ) :=
  2*L N * (3*(x+y)-2*(N:ℤ)-6*c) + adj N x y c

def shiftWeight (N : ℕ) (d : ℤ) := 2*U N*d

def share (A : Cubic.Mat N) (i j k : Fin N) : ℤ :=
  tri A i j k * (2 * sideCost N (deg A i) (deg A j) (common A i j) +
    Faces.shift (shiftWeight N) A i j k)

theorem on_red (h : Avoiding 2 b A) (e : A i j = 1) :
    (∑ k, share A i j k) =
      common A i j * (2 * sideCost N (deg A i) (deg A j) (common A i j)) := by
  let g := fun k => 2 * sideCost N (deg A i) (deg A j) (common A i j) +
      Faces.shift (shiftWeight N) A i j k
  have eq : (∑ k, share A i j k) = ∑ k ∈ redCommon A i j, g k := by
    have he : redCommon A i j = univ.filter (fun k => A i k = 1 ∧ A j k = 1) := by
      ext k
      simp
    rw [he,sum_filter]
    refine sum_congr rfl fun k _ => ?_
    unfold share tri
    rw [h.symm k i,e]
    rcases h.binary i k with a|a <;> rcases h.binary j k with b|b <;> simp [a,b,g]
  rw [eq]
  unfold g
  rw [sum_add_distrib,Faces.swap_shift _ h,add_zero,sum_const,nsmul_eq_mul,card_redCommon h]

theorem charge_edge (h : Avoiding 2 b A) (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5)
    (i j : Fin N) : 4 * term A i j ≤ ∑ k, share A i j k := by
  by_cases ne : i=j
  · subst j
    simp [term,share,tri,h.loopless]
  unfold term
  rw [ite_eq_right ne]
  have di := Series.max_degree h (by omega) i
  have dj := Series.max_degree h (by omega) j
  have sw := Bare.symmetry h i j
  unfold extra
  rw [← sw]
  rcases h.binary i j with blue|red
  · have := card_redCommon h i j
    have := blue_pair_red_common 2 b i j ne blue
    have := deficit_nonnegative h i j
    have r := blue_bound hn eq di dj (show 0 ≤ common A i j by omega) (by omega)
    simp [blue,share,tri,ind]
    omega
  · rw [on_red h red,red]
    have := h.red_cap i j red
    have := card_redCommon h i j
    have hc : common A i j = 0 ∨ common A i j = 1 ∨ common A i j = 2 := by omega
    obtain ⟨alone,a,c⟩ := red_bound hn eq (deg_nonneg h i) (deg_nonneg h j) di dj
    rcases hc with e|e|e
    · simp [ind,red,e]
      omega
    · simp [ind,red,e,sideCost,adj]
      unfold one at a
      linarith only [a]
    · simp [ind,red,e,sideCost,adj]
      unfold two at c
      linarith only [c]

theorem plain (f : Series.Face A i j k) (h : Avoiding 2 b A) (eq : (N:ℤ) = 2*b+5) :
    adj N (deg A i) (deg A j) (common A i j) ≤ 0 := by
  have := f.side h
  have := f.rot.side h
  have := f.rot.rot.side h
  unfold adj
  split
  · exact mul_nonpos_of_nonneg_of_nonpos (by unfold U; positivity) (by omega)
  · exact le_rfl

theorem charge_face (h : Avoiding 2 b A) (eq : (N:ℤ) = 2*b+5)
    (a : A i j = 1) (d : A j k = 1) (c : A k i = 1) :
    share A i j k + share A j k i + share A k i j ≤ 0 := by
  simp only [share,tri,a,d,c,one_mul]
  have non : 0 ≤ L N := by unfold L; positivity
  let u := shiftWeight N
  by_cases hex : ∃ l, A i l = 1 ∧ A j l = 1 ∧ A k l = 1
  · obtain ⟨l,p,q,r⟩ := hex
    obtain ⟨e1,t1⟩ := Faces.four_side u h a d c p q r
    obtain ⟨e2,t2⟩ := Faces.four_side u h d c a q r p
    obtain ⟨e3,t3⟩ := Faces.four_side u h c a d r p q
    have hk := k4_deg h a ((h.symm i k).trans c) p d q r
    have dl : 3 ≤ deg A l := by
      have sub : ({i,j,k} : Finset (Fin N)) ⊆ redNeighbors A l := by
        exact insert_subset (mem_redNeighbors.mpr ((h.symm l i).trans p))
          (insert_subset (mem_redNeighbors.mpr ((h.symm l j).trans q))
            (singleton_subset_iff.mpr (mem_redNeighbors.mpr ((h.symm l k).trans r))))
      have size := card_le_card sub
      rw [card_insert_of_notMem (by simp [red_ne h a,Ne.symm (red_ne h c)]),
        card_pair (red_ne h d)] at size
      have := card_redNeighbors h l
      omega
    have low : deg A i + deg A j + deg A k ≤ (N:ℤ)+6 := by omega
    have high : deg A i + deg A j + deg A k + deg A l ≤ (N:ℤ)+15 := by omega
    have x := mul_le_mul_of_nonneg_left low non
    have y := mul_le_mul_of_nonneg_left high (show 0 ≤ U N by unfold U; positivity)
    rw [e1,e2,e3,t1,t2,t3]
    simp only [sideCost,adj,ite_true,Faces.U,u,shiftWeight]
    linarith only [x,y]
  · push Not at hex
    have f : Series.Face A i j k := ⟨a,d,c,hex⟩
    have t1 := (Faces.plain_side u h a d c hex).2
    have t2 := (Faces.plain_side u h d c a f.rot.empty).2
    have t3 := (Faces.plain_side u h c a d f.rot.rot.empty).2
    have tot := f.out h
    have sum : deg A i + deg A j + deg A k ≤
        (N:ℤ) + common A i j + common A j k + common A k i := by omega
    have extra := mul_le_mul_of_nonneg_left sum non
    rw [t1,t2,t3]
    unfold sideCost
    linarith only [extra,plain f h eq,plain f.rot h eq,plain f.rot.rot h eq]

theorem nonpos (h : Avoiding 2 b A) (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5) :
    (∑ i, ∑ j, term A i j) ≤ 0 := by
  have pt (i j k : Fin N) : share A i j k + share A j k i + share A k i j ≤ 0 := by
    by_cases hr : A i j = 1 ∧ A j k = 1 ∧ A k i = 1
    · exact charge_face h eq hr.1 hr.2.1 hr.2.2
    rcases h.binary i j with x|x <;> rcases h.binary j k with y|y <;>
      rcases h.binary k i with z|z <;> simp [x,y,z,share,tri] at hr ⊢
  have tot := sum_nonpos (s:=univ) fun i _ => sum_nonpos (s:=univ) fun j _ =>
    sum_nonpos (s:=univ) fun k _ => pt i j k
  simp only [sum_add_distrib] at tot
  change tripleSum (share A) + tripleSum (fun i j k => share A j k i) +
    tripleSum (fun i j k => share A k i j) ≤ 0 at tot
  rw [Faces.rotate (fun i j k => share A j k i),Faces.rotate (share A)] at tot
  have le := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    charge_edge h hn eq i j
  simp only [← mul_sum] at le
  change 4 * (∑ i, ∑ j, term A i j) ≤ tripleSum (share A) at le
  omega

theorem exclude (h : Avoiding 2 b A) (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5) : False := by
  have := negative h hn eq
  have := nonpos h hn eq
  have := ledger h
  omega

end BookAudit.Tail
