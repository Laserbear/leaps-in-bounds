import NoTile45

/-! The label on a side with two pages is the degree of the opposite
vertex plus the page counts on the other two sides. At a corner with
two doubled sides, the two opposite faces have a lower bound on the
sum of their labels. -/
namespace BookAudit.At45
open LeapsInBounds.Proofs.BookRamseyWeighted
open BookAudit.Series (Face Page missed)

variable {A : Mat} {i j k p : V}
set_option maxHeartbeats 2000000

def label (A : Mat) (i j k : V) :=
  deg A k + common A j k + common A k i

theorem exchange (h : Avoiding 2 20 A) (i j k : V) : label A i j k = label A j i k := by
  unfold label
  rw [Diamond.comm h j k,Diamond.comm h k i]
  ring

theorem other_corner (f : Face A i j k) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (c : common A k i = 2)
    (hi : 6 + common A j k + 2 < deg A i) :
    ∃ p q, Page 20 A i j k p ∧ Page 20 A i k j q ∧
      deg A i + 25 - common A j k ≤ label A i j p + label A i k q := by
  obtain ⟨p,q,u,v,bound⟩ := f.corner h a c
  refine ⟨p,q,u,v,?_⟩
  have x := u.bound
  have y := v.bound
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := v.adj.rot.side h
  have := v.adj.rot.rot.side h
  rw [Diamond.comm h k j,Diamond.comm h j i,a] at y
  rw [a,c] at bound
  unfold label
  norm_num [V] at bound
  omega

theorem at_limit (u : Page 20 A i j k p) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (c : common A k i = 2)
    (hi : deg A i + deg A j = 28 + common A j k) :
    common A j p = 2 ∧ common A p i = 2 ∧ deg A p + deg A i ≤ 30 ∧
    deg A p + deg A j ≤ 30 ∧ label A i j p = deg A p + 4 := by
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := u.bound
  have := u.nn
  unfold label
  omega

theorem near_limit (u : Page 20 A i j k p) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (c : common A k i = 2)
    (hi : 27 + common A j k ≤ deg A i + deg A j)
    (di : 15 ≤ deg A i ∨ 15 ≤ deg A j) (dj : 13 ≤ deg A j ∧ 13 ≤ deg A i) :
    label A i j p ≤ 19 := by
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := u.bound
  have := u.nn
  unfold label
  omega

theorem no_all (f : Face A i j k) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : deg A i = 15) (y : deg A j = 15) (z : deg A k = 15) : False :=
  no_tile h (show Tile A i j k from ⟨f.ij,(h.symm i k).trans f.ki,f.jk,x,y,z,a,
    (Diamond.comm h i k).trans c,b,f.empty⟩)

theorem no_near (f : Face A i j k) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : 16 ≤ deg A i) (y : 13 ≤ deg A j) (z : 13 ≤ deg A k)
    (r : 29 ≤ deg A i + deg A j) (s : 29 ≤ deg A i + deg A k) : False := by
  obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
  have := near_limit u h a c (by omega) (by omega) (by omega)
  have := (Diamond.comm h k j).trans b
  have := near_limit v h ((Diamond.comm h i k).trans c) ((Diamond.comm h j i).trans a)
    (by omega) (by omega) (by omega)
  omega

theorem no_equal (f : Face A i j k) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2)
    (x : deg A i = 15) (y : deg A j = 15) (z : 14 ≤ deg A k) : False := by
  obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
  obtain ⟨d,e,t,_,l⟩ := at_limit u h a c (by omega)
  have := (Diamond.comm h k j).trans b
  have := near_limit v h ((Diamond.comm h i k).trans c) ((Diamond.comm h j i).trans a)
    (by omega) (by omega) (by omega)
  exact no_all u.adj h a d e x y (by omega)

def topRule (x y z : ℤ) : Prop :=
  (16 ≤ x → x+y ≤ 29 ∨ x+z ≤ 29) ∧
  (16 ≤ x → 13 ≤ y → 13 ≤ z → x+y ≤ 28 ∨ x+z ≤ 28) ∧
  (x = 15 → y = 15 → z ≤ 13) ∧
  (x = 16 → y = 14 → 13 ≤ z)

def forkRule (x y z a b c : ℤ) : Prop :=
  a = 2 → b = 1 → c = 2 →
    (x+y=29 → x+z=29 → x≤9) ∧ (x=13 → y=16 → z≠15)

theorem top_proof (f : Face A i j k) (h : Avoiding 2 20 A)
    (a : common A i j = 2) (b : common A j k = 2) (c : common A k i = 2) :
    topRule (deg A i) (deg A j) (deg A k) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    by_contra! high
    have := f.side h
    have := f.rot.rot.side h
    obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
    have a' := (Diamond.comm h i k).trans c
    have c' := (Diamond.comm h j i).trans a
    have b' := (Diamond.comm h k j).trans b
    have := at_limit u h a c (by omega)
    have := at_limit v h a' c' (by omega)
    omega
  · intro x y z
    by_contra! t
    exact no_near f h a b c x y z t.1 t.2
  · intro x y
    by_contra! z
    exact no_equal f h a b c x y z
  · intro x y
    by_contra! z
    obtain ⟨p,u⟩ := f.other h a
    obtain ⟨d,e,_,_,_⟩ := at_limit u h a c (by omega)
    have low := u.lower
    norm_num [V] at low
    exact no_near u.adj h a d e (by omega) (by omega) (by omega) (by omega) (by omega)

theorem fork_proof (f : Face A i j k) (h : Avoiding 2 20 A) :
    forkRule (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  intro a b c
  have a' := (Diamond.comm h i k).trans c
  have c' := (Diamond.comm h j i).trans a
  have b' := (Diamond.comm h k j).trans b
  constructor
  · intro ij ik
    by_contra! hi
    obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
    obtain ⟨d,e,w,k1,m⟩ := at_limit u h a c (by omega)
    have := at_limit v h a' c' (by omega)
    exact no_equal u.adj.rot h d e a (by omega) (by omega) (by omega)
  · intro x y z
    obtain ⟨p,q,u,v,le⟩ := other_corner f h a c (by omega)
    obtain ⟨d,e,w,k1,m⟩ := at_limit u h a c (by omega)
    have := near_limit v h a' c' (by omega) (by omega) (by omega)
    exact no_near u.adj.rot h d e a (by omega) (by omega) (by omega) (by omega) (by omega)

end BookAudit.At45
