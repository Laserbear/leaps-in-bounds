import MiddleCharges

/-! For N = 2b+5, b ≥ 21, the two largest degree sums on an ordinary
triangle with all edges doubled cannot both be within one of b+10
if the smallest degree is at least 13. A related exclusion holds when
just two edges are doubled. -/
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace BookAudit.Series

set_option maxHeartbeats 2000000
variable {N : ℕ} {b : ℤ} {A : Cubic.Mat N} {i j k p : Fin N}

/-- An opposite page on a nearly extremal side. The terms 'missed'
count non-neighbours in the set outside the original triangle. -/
theorem Page.near (u : Page b A i j k p) (h : Avoiding 2 b A)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2)
    (ij : deg A j ≤ deg A i) (lo : b+9 ≤ deg A i + deg A j) :
    missed A i j k p ≤ 1 ∧
    deg A p + missed A i j k p ≤ max (b+11-deg A i) (deg A i) ∧
    (deg A i + deg A j = b+10 → deg A p + missed A i j k p ≤ b+10-deg A i) := by
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := u.bound
  have := u.nn
  omega

theorem Face.maximal (f : Face A i j k) (h : Avoiding 2 b A)
    (hb : 21 ≤ b) (hn : (N:ℤ) = 2*b + 5)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2)
    (ij : deg A j ≤ deg A i) (ik : deg A k ≤ deg A i)
    (ej : deg A i + deg A j = b+10) (ek : deg A i + deg A k = b+10) : False := by
  obtain ⟨p,q,hp,hq,cap⟩ := f.corner h a e
  obtain ⟨p1,_,p3⟩ := hp.near h a c e ij (by omega)
  obtain ⟨q1,_,q3⟩ := hq.near h ((Diamond.comm h i k).trans e)
    ((Diamond.comm h k j).trans c) ((Diamond.comm h j i).trans a) ik (by omega)
  rw [a,c,e] at cap
  have := p3 ej
  have := q3 ek
  omega

theorem Page.near_extra (u : Page b A i j k p) (h : Avoiding 2 b A)
    (hb : 21 ≤ b) (hn : (N:ℤ) = 2*b + 5)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2)
    (ij : deg A j ≤ deg A i) (lo : b+9 ≤ deg A i + deg A j) :
    deg A p + missed A i j k p ≤ deg A i + 1 := by
  by_contra! high
  have := u.adj.rot.side h
  have := u.adj.rot.rot.side h
  have := u.bound
  have := u.nn
  exact u.adj.rot.rot.maximal h hb hn (by omega) a (by omega)
    (by omega) (by omega) (by omega) (by omega)

theorem Face.near (f : Face A i j k) (h : Avoiding 2 b A)
    (hb : 21 ≤ b) (hn : (N:ℤ) = 2*b + 5)
    (a : common A i j = 2) (c : common A j k = 2) (e : common A k i = 2)
    (ij : deg A j ≤ deg A i) (ik : deg A k ≤ deg A i)
    (hj : 13 ≤ deg A j) (hk : 13 ≤ deg A k) :
    deg A i + deg A j ≤ b+8 ∨ deg A i + deg A k ≤ b+8 := by
  by_contra! high
  obtain ⟨p,q,hp,hq,cap⟩ := f.corner h a e
  have xy := f.side h
  have xz := f.rot.rot.side h
  obtain ⟨p1,p2,p3⟩ := hp.near h a c e ij (by omega)
  have p4 := hp.near_extra h hb hn a c e ij (by omega)
  have a' := (Diamond.comm h i k).trans e
  have c' := (Diamond.comm h k j).trans c
  have e' := (Diamond.comm h j i).trans a
  obtain ⟨q1,q2,q3⟩ := hq.near h a' c' e' ik (by omega)
  have q4 := hq.near_extra h hb hn a' c' e' ik (by omega)
  rw [a,c,e] at cap
  omega

theorem Face.two (f : Face A i j k) (h : Avoiding 2 b A)
    (hb : 21 ≤ b) (hn : (N:ℤ) = 2*b + 5)
    (a : common A i j = 2) (c : common A j k = 1) (e : common A k i = 2)
    (ej : deg A i + deg A j = b+9) (ek : deg A i + deg A k = b+9) :
    deg A i ≤ 9 := by
  by_contra! hi
  obtain ⟨p,q,hp,hq,cap⟩ := f.corner h a e
  rw [a,c,e] at cap
  have := (Diamond.comm h i k).trans e
  have := (Diamond.comm h k j).trans c
  have := (Diamond.comm h j i).trans a
  have := hp.adj.rot.side h
  have := hp.adj.rot.rot.side h
  have := hp.bound
  have := hp.nn
  have := hq.adj.rot.side h
  have := hq.adj.rot.rot.side h
  have := hq.bound
  have := hq.nn
  exact hp.adj.rot.rot.maximal h hb hn (by omega) a (by omega)
    (by omega) (by omega) (by omega) (by omega)

end BookAudit.Series

namespace BookAudit.Middle

theorem admissible (w : Sheet) {A : Cubic.Mat w.order} {i j k : Fin w.order}
    (f : Series.Face A i j k) (h : Avoiding 2 w.cap A)
    (hb : 21 ≤ w.cap) (hn : (w.order:ℤ) = 2*w.cap + 5) :
    possible w (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have a := f.side h
  have b := f.rot.side h
  have c := f.rot.rot.side h
  have tot := f.out h
  unfold possible smallSide
  refine ⟨by omega,by omega,by omega,by omega,?_,f.two h hb hn,
    f.rot.two h hb hn,f.rot.rot.two h hb hn⟩
  intro eq
  have x : common A i j = 2 := by omega
  have y : common A j k = 2 := by omega
  have z : common A k i = 2 := by omega
  exact ⟨f.near h hb hn x y z,f.rot.near h hb hn y z x,f.rot.rot.near h hb hn z x y⟩

end BookAudit.Middle
