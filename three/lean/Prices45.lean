import Gates45
import MiddleCharges

/-! Three nonnegative coefficients suffice, at degrees 13, 14 and 15.
The label transferred across a side is charged at both ends. -/
namespace BookAudit.At45
open LeapsInBounds.Proofs.BookRamseyWeighted
open BookAudit.Series (Face)

structure Sheet where
  low : ℤ
  high : ℤ
  shift : ℤ
  p13 : ℕ
  p14 : ℕ
  p15 : ℕ
  rows : List Middle.Charge

abbrev Sheet.mid (w : Sheet) : Middle.Sheet :=
  ⟨45,20,26,w.shift,0,w.low,w.high,w.rows⟩

def Sheet.top (_w : Sheet) : ℕ := 26
variable (w : Sheet)

def price (x : ℤ) : ℤ :=
  if x = 13 then w.p13 else if x = 14 then w.p14 else if x = 15 then w.p15 else 0

def cut (x : ℤ) : ℤ := if x = 13 then 17 else 18

def localCost (x y z a b c : ℤ) : ℤ :=
  let h := a+b+c
  price w x * ((if a = 2 then max 0 (z+h-2-cut x) else 0)
    + (if c = 2 then max 0 (y+h-2-cut x) else 0)
    - (if a = 2 ∧ c = 2 then max 0 (x+29-h-2*cut x) else 0))

def faceCost (x y z a b c : ℤ) : ℤ :=
  Middle.faceCost w.mid x y z a b c + localCost w x y z a b c +
    localCost w y z x b c a + localCost w z x y c a b

theorem cycleCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w y z x b c a := by
  unfold faceCost
  rw [Middle.cycleCost w.mid x y z]
  ring

theorem flipCost (x y z a b c : ℤ) : localCost w x y z a b c = localCost w x z y c b a := by
  unfold localCost
  dsimp only
  simp only [and_comm,add_comm,add_left_comm]

theorem swapCost (x y z a b c : ℤ) : faceCost w x y z a b c = faceCost w x z y c b a := by
  unfold faceCost
  rw [Middle.swapCost w.mid x y z,flipCost w x y z,flipCost w y z x,flipCost w z x y]
  ring

def smallSide (x y a s : ℤ) : Prop := a = 1 ∨ (a = 2 ∧ x+y ≤ 24+s)

def corner (x y z a b c : ℤ) : Prop :=
  (a+b+c = 6 → topRule x y z ∧ topRule x z y) ∧
  forkRule x y z a b c ∧ forkRule x z y c b a

def possible (x y z a b c : ℤ) : Prop :=
  let s := a+b+c
  x+y+z ≤ 45+s ∧
  smallSide x y a s ∧ smallSide y z b s ∧ smallSide z x c s ∧
  corner x y z a b c ∧ corner y z x b c a ∧ corner z x y c a b

instance (x y a s : ℤ) : Decidable (smallSide x y a s) := by
  unfold smallSide; infer_instance

instance (x y z : ℤ) : Decidable (topRule x y z) := by
  unfold topRule; infer_instance

instance (x y z a b c : ℤ) : Decidable (forkRule x y z a b c) := by
  unfold forkRule; infer_instance

instance (x y z a b c : ℤ) : Decidable (corner x y z a b c) := by
  unfold corner; infer_instance

instance (x y z a b c : ℤ) : Decidable (possible x y z a b c) := by
  unfold possible; dsimp only; infer_instance

theorem cyclePossible {x y z a b c : ℤ} (t : possible x y z a b c) :
    possible y z x b c a := by
  obtain ⟨hs,r,s,u,e,p,q⟩ := t
  unfold possible
  dsimp only
  rw [show b+c+a = a+b+c by ring]
  exact ⟨by omega,s,u,r,p,q,e⟩

theorem swapPossible {x y z a b c : ℤ} (t : possible x y z a b c) :
    possible x z y c b a := by
  obtain ⟨hs,r,s,u,e,p,q⟩ := t
  unfold possible
  dsimp only
  rw [show c+b+a = a+b+c by ring,show x+z+y = x+y+z by ring]
  have sy (d e t g : ℤ) (h : smallSide d e t g) : smallSide e d t g := by
    unfold smallSide; rw [add_comm e d]; exact h
  have fl {x y z a b c : ℤ} (h : corner x y z a b c) : corner x z y c b a :=
    ⟨fun u => (h.1 (by omega)).symm,h.2.2,h.2.1⟩
  exact ⟨hs,sy _ _ _ _ u,sy _ _ _ _ s,sy _ _ _ _ r,fl e,fl q,fl p⟩

theorem cornerOK {A : Mat} {i j k : V} (f : Face A i j k) (h : Avoiding 2 20 A) :
    corner (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have flip := f.flip h
  have bar := fork_proof flip h
  rw [Diamond.comm h i k,Diamond.comm h k j,Diamond.comm h j i] at bar
  refine ⟨?_,fork_proof f h,bar⟩
  intro eq
  have := f.side h
  have := f.rot.side h
  have := f.rot.rot.side h
  have := Diamond.comm h i k
  have := Diamond.comm h k j
  have := Diamond.comm h j i
  exact ⟨top_proof f h (by omega) (by omega) (by omega),
    top_proof flip h (by omega) (by omega) (by omega)⟩

theorem admissible {A : Mat} {i j k : V} (f : Face A i j k) (h : Avoiding 2 20 A) :
    possible (deg A i) (deg A j) (deg A k) (common A i j) (common A j k) (common A k i) := by
  have := f.side h
  have := f.rot.side h
  have := f.rot.rot.side h
  have tot := f.out h
  norm_num [V] at tot
  unfold possible smallSide
  exact ⟨by omega,by omega,by omega,by omega,cornerOK f h,cornerOK f.rot h,cornerOK f.rot.rot h⟩

abbrev positive := Middle.positive w.mid
abbrev stop := Middle.stop w.mid
abbrev cost := Middle.cost w.mid
abbrev mult := Middle.mult w.mid
abbrev tetra := Middle.tetra w.mid

structure Valid (w : Sheet) : Prop where
  nn (x : ℤ) (hx : stop w x) : 0 ≤ mult w x
  bound (x m : ℤ) (hx : stop w x) (lm : w.low ≤ m) (hm : m ≤ w.high) : positive w x m
  alone (x y : ℤ) (hx : stop w x) (hy : stop w y) : cost w x y 0 1 ≤ 0
  clique (x y z t : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (ht : stop w t) (sm : x+y+z+t ≤ 53) : tetra w x y z t ≤ 0
  blue (x y c : ℤ) (hx : stop w x) (hy : stop w y) (hc : 0 ≤ c)
    (cx : c ≤ x) (cy : c ≤ y) (cap : c ≤ x+y-23) : cost w x y c 0 ≤ 0
  plain (x y z a b c : ℤ) (hx : stop w x) (hy : stop w y) (hz : stop w z)
    (t : possible x y z a b c) : faceCost w x y z a b c ≤ 0

end BookAudit.At45
