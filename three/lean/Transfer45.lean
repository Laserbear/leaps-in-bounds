import Prices45

/-! On an ordinary doubled side the two faces exchange the excess of their
labels over a threshold. There is no exchange on a four-clique. -/
namespace BookAudit.At45
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
open BookAudit.Series (Face Page missed outside)

variable (w : Sheet) {A : Mat} {i j k p : V}
set_option maxHeartbeats 1000000

def charge (w : Sheet) (A : Mat) (i j k : V) :=
  price w (deg A i) * max 0 (label A i j k - cut (deg A i))

def transfer (w : Sheet) (A : Mat) (i j k : V) : ℤ :=
  if common A i j = 2 then
    ∑ l ∈ redCommon A i j, (1-A k l) * (charge w A i j k - charge w A i j l)
  else 0

theorem zero_sum (h : Avoiding 2 20 A) (i j : V) :
    (∑ k ∈ redCommon A i j, transfer w A i j k) = 0 := by
  by_cases e : common A i j = 2
  · simp only [transfer,e,ite_true]
    let C := redCommon A i j
    let f := fun k l => (1-A k l)*(charge w A i j k - charge w A i j l)
    have eq : (∑ k ∈ C, ∑ l ∈ C, f k l) = -(∑ k ∈ C, ∑ l ∈ C, f k l) := by
      conv_lhs => rw [sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      unfold f
      rw [h.symm k l]
      ring
    change (∑ k ∈ C, ∑ l ∈ C, f k l) = 0
    omega
  simp [transfer,e]

theorem four_zero (h : Avoiding 2 20 A) (ij : A i j = 1) (ik : A i k = 1)
    (jk : A j k = 1) (ip : A i p = 1) (jp : A j p = 1) (kp : A k p = 1) :
    transfer w A i j k = 0 := by
  have ne := red_ne h kp
  have eq := pair_set h ij ik jk ip jp ne
  simp [transfer,eq,sum_pair ne,kp]

theorem other_ne (h : Avoiding 2 20 A) (f : Face A i j k)
    (u : Page 20 A i j k p) (a : common A i j = 2) (c : common A k i = 2)
    (hi : 13 ≤ deg A i) : k ≠ p := by
  rintro rfl
  have lower : ((outside A i j k).card:ℤ) ≤ missed A i j k k := by
    unfold missed Diamond.miss
    rw [sum_boole]
    apply Int.ofNat_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨v,t⟩ := mem_inter.mp hz
    obtain ⟨⟨_,p1⟩,⟨_,p2⟩⟩ := mem_blueCommon.mp t
    have p3 := (mem_blueNeighbors.mp v).2
    exact mem_filter.mpr ⟨mem_univ _,p1,p2,p3,p3⟩
  have tot := f.out h
  norm_num [V] at tot
  have := u.bound
  have := f.rot.side h
  have := f.rot.rot.side h
  omega

theorem on_page (h : Avoiding 2 20 A) (f : Face A i j k)
    (u : Page 20 A i j k p) (a : common A i j = 2) (c : common A k i = 2)
    (hi : 13 ≤ deg A i) :
    transfer w A i j k = charge w A i j k - charge w A i j p := by
  have ne := other_ne h f u a c hi
  have eq := pair_set h f.ij ((h.symm i k).trans f.ki) f.jk
    ((h.symm i p).trans u.adj.ki) u.adj.jk ne
  simp [transfer,a,eq,sum_pair ne,u.blue]

theorem price_nn (x : ℤ) : 0 ≤ price w x := by unfold price; split_ifs <;> positivity

theorem small (h : Avoiding 2 20 A) (f : Face A i j k) :
    transfer w A i j k ≤ (if common A i j = 2 then charge w A i j k else 0) := by
  by_cases a : common A i j = 2
  · obtain ⟨p,hp,ne⟩ := exists_mem_ne
      (show 1 < (redCommon A i j).card by have := card_redCommon h i j; omega) k
    obtain ⟨ip,jp⟩ := mem_redCommon.mp hp
    have eq := pair_set h f.ij ((h.symm i k).trans f.ki) f.jk ip jp ne.symm
    have kp := (h.binary k p).resolve_right (f.empty p ip jp)
    have cn : 0 ≤ charge w A i j p :=
      mul_nonneg (price_nn w _) (le_max_left _ _)
    simp only [transfer,a,ite_true,eq,sum_pair ne.symm,kp,sub_self,mul_zero,zero_add,
      sub_zero,one_mul]
    omega
  simp [transfer,a]

theorem local_bound (h : Avoiding 2 20 A) (f : Face A i j k) :
    transfer w A i j k + transfer w A i k j ≤
    localCost w (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have a' := Diamond.comm h i k
  have b' := Diamond.comm h k j
  have c' := Diamond.comm h j i
  have nn := price_nn w (deg A i)
  by_cases e : common A i j = 2 ∧ common A k i = 2
  · obtain ⟨a,c⟩ := e
    by_cases hi : 13 ≤ deg A i
    · have := f.rot.side h
      obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
      have al := on_page w h f u a c hi
      have bl := on_page w h (f.flip h) v (a'.trans c) (c'.trans a) hi
      rw [al,bl]
      have arith :
          max 0 (deg A i + 25 - common A j k - 2*cut (deg A i)) ≤
            max 0 (label A i j p - cut (deg A i)) + max 0 (label A i k q - cut (deg A i)) := by omega
      have x := mul_le_mul_of_nonneg_left arith nn
      have r1 : label A i j k = deg A k + (2+common A j k+2) - 2 := by unfold label; omega
      have r2 : label A i k j = deg A j + (2+common A j k+2) - 2 := by unfold label; omega
      have r3 : deg A i + 29 - (2+common A j k+2) = deg A i + 25 - common A j k := by omega
      simp only [charge,localCost,a,c,r1,r2,r3,and_self,ite_true]
      linarith only [x]
    have pr : price w (deg A i) = 0 := by unfold price; split_ifs <;> omega
    simp [transfer,localCost,charge,pr]
  have x := small w h f
  have y := small w h (f.flip h)
  rw [a'] at y
  unfold localCost
  dsimp only
  rw [ite_eq_right e,sub_zero,mul_add]
  refine (add_le_add x y).trans_eq ?_
  have n1 : common A i j = 2 → label A i j k =
      deg A k + (common A i j + common A j k + common A k i)-2 := by unfold label; omega
  have n2 : common A k i = 2 → label A i k j =
      deg A j + (common A i j + common A j k + common A k i)-2 := by unfold label; omega
  by_cases a : common A i j = 2
  · have c : common A k i ≠ 2 := fun v => e ⟨a,v⟩
    simp [charge,n1 a,a,c]
  by_cases c : common A k i = 2
  · simp [charge,n2 c,a,c]
  simp [a,c]

end BookAudit.At45
