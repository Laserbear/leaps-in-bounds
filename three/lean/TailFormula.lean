import TailPack

/-! Evaluate an integer expression both at a point and in homogeneous
coordinates. Addition pads the lower degree with the common denominator. -/
namespace BookAudit.Kronecker

def Scaled (v : Point) (r : ℤ) (p : Pack) (x : ℤ) :=
  Holds v p (r^p.degree * x)

def join (den p q : Pack) :=
  (p.times (den.pow (q.degree-p.degree))).plus
    (q.times (den.pow (p.degree-q.degree)))

variable {v : Point} {r x y : ℤ} {p q den : Pack}

theorem Scaled.times (hp : Scaled v r p x) (hq : Scaled v r q y) :
    Scaled v r (p.times q) (x*y) := by
  have := Holds.times hp hq
  unfold Scaled
  rw [show (p.times q).degree = p.degree + q.degree from rfl,pow_add]
  convert this using 1
  ring

theorem Scaled.pow (hp : Scaled v r p x) (n : ℕ) :
    Scaled v r (p.pow n) (x^n) := by
  have := Holds.pow hp n
  unfold Scaled
  rw [show (p.pow n).degree = p.degree*n from rfl,pow_mul,← mul_pow]
  exact this

theorem Scaled.pad (hp : Scaled v r p x) (hr : Holds v den r) (e : den.degree = 1)
    (n : ℕ) : Scaled v r (p.times (den.pow n)) x := by
  have hh := Holds.times hp (hr.pow n)
  unfold Scaled
  simp only [Pack.times,Pack.pow,e,one_mul,pow_add] at *
  convert hh using 1
  ring

theorem Scaled.plus (hp : Scaled v r p x) (hq : Scaled v r q y)
    (hr : Holds v den r) (e : den.degree = 1) :
    Scaled v r (join den p q) (x+y) := by
  have eq : (p.times (den.pow (q.degree-p.degree))).degree =
      (q.times (den.pow (p.degree-q.degree))).degree := by
    simp only [Pack.times,Pack.pow,e,one_mul]; omega
  have hh := Holds.plus (hp.pad hr e _) (hq.pad hr e _) eq
  rw [← eq,← mul_add] at hh
  exact hh

theorem Scaled.num (v : Point) (r z : ℤ) : Scaled v r (Pack.num z) z := by
  simpa [Scaled,Pack.num] using Holds.num v z

inductive Key | n | x | y | c | h
inductive Expr where
  | lit (k : ℤ)
  | key (k : Key)
  | add (a b : Expr)
  | mul (a b : Expr)
  | pow (a : Expr) (k : ℕ)

instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩
instance : Pow Expr ℕ := ⟨.pow⟩
instance : Neg Expr := ⟨fun s => .mul (.lit (-1)) s⟩
instance : Sub Expr := ⟨fun u v => u + -v⟩
instance (k : ℕ) : OfNat Expr k := ⟨.lit k⟩

def Expr.val (a : Key → ℤ) : Expr → ℤ
  | .lit z => z
  | .key k => a k
  | .add p q => p.val a + q.val a
  | .mul p q => p.val a * q.val a
  | .pow p k => (p.val a)^k

def Expr.calc (a : Key → Pack) (den : Pack) : Expr → Pack
  | .lit z => Pack.num z
  | .key k => a k
  | .add p q => join den (p.calc a den) (q.calc a den)
  | .mul p q => (p.calc a den).times (q.calc a den)
  | .pow p k => (p.calc a den).pow k

theorem Expr.agrees {a : Key → ℤ} {b : Key → Pack} (f : Expr)
    (h : ∀ k, Scaled v r (b k) (a k)) (hr : Holds v den r) (e : den.degree = 1) :
    Scaled v r (f.calc b den) (f.val a) := by
  induction f with
  | lit k => exact Scaled.num v r k
  | key k => exact h k
  | add _ _ ih jh => exact ih.plus jh hr e
  | mul _ _ ih jh => exact ih.times jh
  | pow _ k ih => exact ih.pow k

theorem Expr.nonneg {a : Key → ℤ} {b : Key → Pack} (f : Expr)
    (h : ∀ k, Scaled v r (b k) (a k)) (hr : Holds v den r) (e : den.degree = 1)
    (hv : v.good) (rp : 0 < r) (check : (f.calc b den).ok = true) :
    0 ≤ f.val a := by
  have pos := Holds.nonneg (f.agrees h hr e) hv check
  exact nonneg_of_mul_nonneg_right pos (by positivity)

@[simp] theorem val_key (a : Key → ℤ) (k : Key) :
    (Expr.key k).val a = a k := rfl
@[simp] theorem val_lit (a : Key → ℤ) (k : ℤ) :
    (Expr.lit k).val a = k := rfl
@[simp] theorem val_const (a : Key → ℤ) (k : ℕ) :
    (OfNat.ofNat k : Expr).val a = (k : ℤ) := rfl
@[simp] theorem val_neg (a : Key → ℤ) (f : Expr) :
    (-f).val a = -f.val a := by change (-1:ℤ) * f.val a = _; ring
@[simp] theorem val_add (a : Key → ℤ) (f g : Expr) :
    (f+g).val a = f.val a + g.val a := rfl
@[simp] theorem val_sub (a : Key → ℤ) (f g : Expr) :
    (f-g).val a = f.val a - g.val a := by
  change (f+ -g).val a = _
  rw [val_add,val_neg,sub_eq_add_neg]
@[simp] theorem val_mul (a : Key → ℤ) (f g : Expr) :
    (f*g).val a = f.val a * g.val a := rfl
@[simp] theorem val_pow (a : Key → ℤ) (f : Expr) (k : ℕ) :
    (f^k).val a = f.val a ^ k := rfl

end BookAudit.Kronecker
