import TailCone

/-! Three domains. The vertex and red domains are triangles with
three coordinates. The blue-pair domain is a tetrahedron. -/
namespace BookAudit.Kronecker

inductive Domain | vertex | blue | red

def env {α : Type} (n x y c h : α) : Key → α
  | .n => n
  | .x => x
  | .y => y
  | .c => c
  | .h => h

def param (n : ℤ) := (Pack.num n).plus free

def total (t : Domain) (g : Map4) : Pack :=
  let w := ((linear g 0).plus (linear g 1)).plus (linear g 2)
  match t with
  | .blue => w.plus (linear g 3)
  | _ => w

def denom (t : Domain) (g : Map4) := (Pack.num 2).times (total t g)
def args (t : Domain) (g : Map4) : Key → Pack :=
  let n := param 97
  let d := param 104
  let e := param 110
  let O := Pack.num 0
  let a := linear g 0
  let b := linear g 1
  let c := linear g 2
  let inv := (Pack.num (-1)).times e
  let big := d.times (total t g)
  match t with
  | .vertex => env n (d.times (a.plus b)) O O (d.times a)
  | .blue => env n (big.plus (inv.times a)) (big.plus (inv.times b)) (e.times c) O
  | .red => env n (d.times a) (d.times (a.plus b)) O O

def checkRegion (t : Domain) (f : Expr) (g : Map4) :=
  (f.calc (args t g) (denom t g)).ok

def verify (t : Domain) (f : Expr) (tree : Tree) :=
  tree.check (checkRegion t f) unit

structure Linear (v : Point) (p : Pack) (x : ℤ) : Prop where
  holds : Holds v p x
  one : p.degree = 1

variable {p q : Pack} {v : Point} {x y z : ℤ}

theorem Linear.plus (h : Linear v p x) (g : Linear v q y) :
    Linear v (p.plus q) (x+y) := ⟨h.holds.lin g.holds h.one g.one,h.one⟩

theorem Linear.times (h : Linear v p x) (g : Holds v q y) (e : q.degree = 0) :
    Linear v (q.times p) (y*x) :=
  ⟨g.times h.holds,by simp only [Pack.times,e,h.one,zero_add]⟩

theorem Linear.scaled (h : Linear v p x) (r : ℤ) (e : r*z = x) : Scaled v r p z := by
  rw [Scaled,h.one,pow_one,e]
  exact h.holds

theorem param_holds (v : Point) (n : ℤ) : Holds v (param n) (n+v.u) :=
  (Holds.num v n).plus (free_holds v) rfl

def amount (t : Domain) (l : Vec) : ℤ :=
  let w := l 0 + l 1 + l 2
  match t with
  | .blue => w + l 3
  | _ => w

def Inside (t : Domain) (a : Key → ℤ) (l : Vec) : Prop :=
  let n := a .n
  let r := 2 * amount t l
  0 < amount t l ∧ match t with
  | .vertex => r*a .x = (n+7)*(l 0+l 1) ∧ a .y = 0 ∧ a .c = 0 ∧ r*a .h = (n+7)*l 0
  | .blue => r*a .x = (n+7)*amount t l - (n+13)*l 0 ∧
             r*a .y = (n+7)*amount t l - (n+13)*l 1 ∧
             r*a .c = (n+13)*l 2 ∧ a .h = 0
  | .red => r*a .x = (n+7)*l 0 ∧ r*a .y = (n+7)*(l 0+l 1) ∧ a .c = 0 ∧ a .h = 0

theorem Inside.stretch {t : Domain} {a : Key → ℤ} {l m : Vec} (h : Inside t a l)
    (k : ℤ) (hk : 0 < k) (he : ∀ i, m i = k * l i) : Inside t a m := by
  have eq : amount t m = k * amount t l := by
    cases t <;> simp only [amount,he] <;> ring
  rcases h with ⟨p,rest⟩
  refine ⟨by rw [eq];exact mul_pos hk p,?_⟩
  cases t <;> simp only [eq,he] at * <;> obtain ⟨q,r,s,u⟩ := rest <;>
    refine ⟨?_,?_,?_,?_⟩
  · linear_combination k*q
  · exact r
  · exact s
  · linear_combination k*u
  · linear_combination k*q
  · linear_combination k*r
  · linear_combination k*s
  · exact u
  · linear_combination k*q
  · linear_combination k*r
  · exact s
  · exact u

theorem apply_region {t : Domain} {a : Key → ℤ} {g : Map4} {l : Vec} {f : Expr}
    (h : Inside t a (mul g l)) (hn : 97 ≤ a .n) (hl : ∀ i, 0 ≤ l i)
    (ok : checkRegion t f g = true) : 0 ≤ f.val a := by
  let v := point (a .n-97) l
  have hv : v.good := ⟨sub_nonneg.mpr hn,hl 0,hl 1,hl 3,hl 2⟩
  have lin (i : Axis) : Linear v (linear g i) (mul g l i) :=
    ⟨linear_holds _ _ _ _,rfl⟩
  have tot : Linear v (total t g) (amount t (mul g l)) := by
    have w := ((lin 0).plus (lin 1)).plus (lin 2)
    cases t
    · exact w
    · exact w.plus (lin 3)
    · exact w
  have r := tot.times (Holds.num v 2) rfl
  have plain (i : ℤ) : Holds v (param (97+i)) (a .n+i) := by
    have he : 97+i+v.u = a .n+i := by simp only [v,point]; ring
    rw [← he]
    exact param_holds v _
  have n : Holds v (param 97) (a .n) := by simpa using plain 0
  have d : Holds v (param 104) (a .n+7) := plain 7
  have e : Holds v (param 110) (a .n+13) := plain 13
  have inv := (Holds.num v (-1)).times e
  obtain ⟨hp,inside⟩ := h
  refine f.nonneg (b:=args t g) (den:=denom t g) ?_ r.holds r.one hv (by omega) ok
  have reg : Scaled v (2*amount t (mul g l)) (param 97) (a .n) := by
    rw [Scaled,show (param 97).degree = 0 from rfl,pow_zero,one_mul]
    exact n
  have zero {k : Key} (hz : a k = 0) :
      Scaled v (2*amount t (mul g l)) (Pack.num 0) (a k) := by
    rw [hz]; exact Scaled.num _ _ _
  cases t <;> obtain ⟨q,s,u,w⟩ := inside
  · intro k
    cases k
    · exact reg
    · exact (((lin 0).plus (lin 1)).times d rfl).scaled _ q
    · exact zero s
    · exact zero u
    · exact ((lin 0).times d rfl).scaled _ w
  · intro k
    cases k
    · exact reg
    · exact ((tot.times d rfl).plus ((lin 0).times inv rfl)).scaled _ (by rw [q]; ring)
    · exact ((tot.times d rfl).plus ((lin 1).times inv rfl)).scaled _ (by rw [s]; ring)
    · exact ((lin 2).times e rfl).scaled _ u
    · exact zero w
  · intro k
    cases k
    · exact reg
    · exact ((lin 0).times d rfl).scaled _ q
    · exact (((lin 0).plus (lin 1)).times d rfl).scaled _ s
    · exact zero u
    · exact zero w

theorem valid {t : Domain} {a : Key → ℤ} {f : Expr} {tree : Tree}
    (ok : verify t f tree = true) (hn : 97 ≤ a .n)
    (l : Vec) (hl : ∀ i, 0 ≤ l i) (h : Inside t a l) : 0 ≤ f.val a := by
  obtain ⟨g,z,k,c,nz,p,e⟩ := tree.cover (f:=checkRegion t f) ok l hl
  exact apply_region (h.stretch k p e) hn nz c

end BookAudit.Kronecker
