import TailFormula

/-!
A tree of bisections of the nonnegative orthant. Coordinates are kept
integral by doubling the image in the old cone at each split. -/
namespace BookAudit.Kronecker

abbrev Axis := Fin 4
abbrev Vec := Axis → ℤ
abbrev Map4 := Axis → Axis → ℕ

def mul (m : Map4) (x : Vec) (i : Axis) : ℤ :=
  ∑ j, (m i j:ℤ) * x j

def unit : Map4 := fun i j => if i = j then 1 else 0

def split (m : Map4) (i j : Axis) : Map4 := fun k h =>
  if h = i then m k i + m k j else 2*m k h

def sub (x : Vec) (i j : Axis) : Vec := fun h =>
  if h = i then 2*x i else if h = j then x j - x i else x h

theorem split_mul (m : Map4) (x : Vec) (i j : Axis) (ne : i ≠ j) (k : Axis) :
    mul (split m i j) (sub x i j) k = 2 * mul m x k := by
  have pt (h : Axis) :
      (split m i j k h : ℤ) * sub x i j h =
      2 * ((m k h:ℤ) * x h) + (if h=i then 2*(m k j:ℤ)*x i else 0) -
        (if h=j then 2*(m k j:ℤ)*x i else 0) := by
    by_cases hi : h=i
    · subst h; simp [split,sub,ne]; ring
    by_cases hj : h=j
    · subst h; simp [split,sub,Ne.symm ne]; ring
    simp [split,sub,hi,hj]
    ring
  simp only [mul,pt,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_sub_cancel_right]

inductive Tree where
  | leaf
  | cut (i j : Axis) (a b : Tree)

def Tree.check (f : Map4 → Bool) (m : Map4) : Tree → Bool
  | .leaf => f m
  | .cut i j a b =>
    decide (i ≠ j) && a.check f (split m i j) && b.check f (split m j i)

theorem Tree.exists_region {f : Map4 → Bool} {m : Map4} {x : Vec}
    (tree : Tree) (ok : tree.check f m = true) (hx : ∀ i, 0 ≤ x i) :
    ∃ (g : Map4) (z : Vec) (k : ℤ), f g = true ∧ (∀ i, 0 ≤ z i) ∧
      0 < k ∧ ∀ i, mul g z i = k * mul m x i := by
  induction tree generalizing m x with
  | leaf =>
    exact ⟨m,x,1,ok,hx,by decide,fun i => (one_mul _).symm⟩
  | cut i j a b left right =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have subok (g h : Axis) (le : x g ≤ x h) : ∀ t, 0 ≤ sub x g h t := by
      intro t
      have := hx g
      have := hx t
      unfold sub; split_ifs <;> omega
    rcases le_total (x i) (x j) with ij|ji
    · obtain ⟨g,z,k,c,u,p,e⟩ := left ok.1.2 (subok i j ij)
      refine ⟨g,z,2*k,c,u,by omega,fun t => ?_⟩
      rw [e,split_mul _ _ _ _ ok.1.1]
      ring
    · obtain ⟨g,z,k,c,u,p,e⟩ := right ok.2 (subok j i ji)
      refine ⟨g,z,2*k,c,u,by omega,fun t => ?_⟩
      rw [e,split_mul _ _ _ _ (Ne.symm ok.1.1)]
      ring

theorem Tree.cover {f : Map4 → Bool} (tree : Tree) (ok : tree.check f unit = true)
    (x : Vec) (hx : ∀ i, 0 ≤ x i) :
    ∃ (g : Map4) (z : Vec) (k : ℤ), f g = true ∧ (∀ i, 0 ≤ z i) ∧
      0 < k ∧ ∀ i, mul g z i = k * x i := by
  simpa [mul,unit,ite_mul] using tree.exists_region ok hx

/-- Omit coordinate 2 from the index. The three-coordinate problems
have no dependence on coordinate 3 and then fit into a shorter integer. -/
def point (u : ℤ) (z : Vec) : Point := ⟨u,z 0,z 1,z 3,z 2⟩

def linear (g : Map4) (i : Axis) : Pack :=
  let r := g i
  ((Pack.atom ⟨r 0,0,1,0,0,0⟩).plus (Pack.atom ⟨r 1,0,0,1,0,0⟩)).plus
    ((Pack.atom ⟨r 2,0,0,0,0,1⟩).plus (Pack.atom ⟨r 3,0,0,0,1,0⟩))

theorem Holds.lin {v : Point} {p q : Pack} {x y : ℤ} (a : Holds v p x)
    (b : Holds v q y) (h : p.degree = 1) (k : q.degree = 1) :
    Holds v (p.plus q) (x+y) := a.plus b (h.trans k.symm)

theorem linear_holds (g : Map4) (i : Axis) (u : ℤ) (z : Vec) :
    Holds (point u z) (linear g i) (mul g z i) := by
  let a := Holds.atom (point u z) ⟨g i 0,0,1,0,0,0⟩
  let b := Holds.atom (point u z) ⟨g i 1,0,0,1,0,0⟩
  let c := Holds.atom (point u z) ⟨g i 2,0,0,0,0,1⟩
  let d := Holds.atom (point u z) ⟨g i 3,0,0,0,1,0⟩
  have e := (a.lin b rfl rfl).lin (c.lin d rfl rfl) rfl rfl
  unfold linear
  dsimp only
  convert e using 1
  simp [mul,Fin.sum_univ_succ,Mon.weight,point]
  ring

def free : Pack := Pack.atom ⟨1,1,0,0,0,0⟩

theorem free_holds (v : Point) : Holds v free v.u := by
  simpa [free,Mon.weight] using Holds.atom v ⟨1,1,0,0,0,0⟩

end BookAudit.Kronecker
