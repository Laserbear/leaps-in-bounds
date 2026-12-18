import TailDigits

/-! Kronecker substitution for one free variable and four homogeneous
coordinates. Carry the sum of absolute values before cancellation through
the arithmetic, so a signed digit cannot wrap around the base. -/
namespace BookAudit.Kronecker
open BookAudit.Digits
set_option exponentiation.threshold 1024

structure Point where
  u : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Point.good (v : Point) : Prop :=
  0 ≤ v.u ∧ 0 ≤ v.a ∧ 0 ≤ v.b ∧ 0 ≤ v.c ∧ 0 ≤ v.d

structure Mon where
  coeff : ℤ
  u : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Mon.index (t : Mon) := t.u + 16*t.a + 160*t.b + 1600*t.c
def Mon.degree (t : Mon) := t.a + t.b + t.c + t.d
def Mon.weight (v : Point) (t : Mon) : ℤ :=
  v.u^t.u * v.a^t.a * v.b^t.b * v.c^t.c * v.d^t.d
def Mon.product (t s : Mon) : Mon :=
  ⟨t.coeff*s.coeff,t.u+s.u,t.a+s.a,t.b+s.b,t.c+s.c,t.d+s.d⟩

theorem Mon.ext_index {t s : Mon} (hu : t.u < 16) (hv : s.u < 16)
    (hd : t.degree < 10) (he : t.degree = s.degree)
    (hi : t.index = s.index) (v : Point) : weight v t = weight v s := by
  unfold degree index at *
  have p : t.u = s.u := by omega
  have q : t.a = s.a := by omega
  have r : t.b = s.b := by omega
  have g : t.c = s.c := by omega
  have h : t.d = s.d := by omega
  simp only [weight,p,q,r,g,h]

def cross (l m : List Mon) : List Mon :=
  l.flatMap fun a => m.map (fun b => a.product b)

theorem total_cross {R : Type} [Semiring R] (l m : List Mon) (f : Mon → R)
    (eq : ∀ t s, f (t.product s) = f t * f s) :
    ((cross l m).map f).sum = (l.map f).sum * (m.map f).sum := by
  induction l with
  | nil => simp [cross]
  | cons t l ih =>
    rw [show cross (t::l) m = m.map (fun s => t.product s) ++ cross l m from rfl]
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,eq,ih,
      List.sum_map_mul_left,List.map_cons,List.sum_cons,add_mul]

structure Pack where
  data : ℤ
  size : ℕ
  free : ℕ
  degree : ℕ

def Holds (v : Point) (p : Pack) (z : ℤ) : Prop :=
  ∃ l : List Mon, (∀ t ∈ l, t.u ≤ p.free ∧ t.degree = p.degree) ∧
    norm Mon.coeff l = p.size ∧
    sum Mon.coeff l (fun t => (base:ℤ)^t.index) = p.data ∧
    sum Mon.coeff l (Mon.weight v) = z

def Pack.atom (t : Mon) : Pack :=
  ⟨t.coeff*(base:ℤ)^t.index,t.coeff.natAbs,t.u,t.degree⟩

def Pack.num (z : ℤ) : Pack := ⟨z,z.natAbs,0,0⟩

def Pack.plus (p q : Pack) : Pack :=
  ⟨p.data+q.data,p.size+q.size,max p.free q.free,p.degree⟩
def Pack.times (p q : Pack) : Pack :=
  ⟨p.data*q.data,p.size*q.size,p.free+q.free,p.degree+q.degree⟩

def Pack.pow (p : Pack) (n : ℕ) : Pack :=
  ⟨p.data^n,p.size^n,p.free*n,p.degree*n⟩

def Pack.ok (p : Pack) : Bool :=
  p.free < 16 && p.degree < 10 && p.size < half &&
  0 ≤ p.data && (p.data.toNat &&& mask 14) == 0

variable {v : Point} {p q : Pack} {x y : ℤ}

theorem Holds.atom (v : Point) (t : Mon) :
    Holds v (Pack.atom t) (t.coeff * Mon.weight v t) := by
  refine ⟨[t],?_⟩
  simp [sum,Digits.norm,Pack.atom]

theorem Holds.num (v : Point) (z : ℤ) : Holds v (Pack.num z) z := by
  simpa [Pack.atom,Pack.num,Mon.index,Mon.degree,Mon.weight]
    using atom v ⟨z,0,0,0,0,0⟩

theorem Holds.plus (a : Holds v p x) (b : Holds v q y)
    (eq : p.degree = q.degree) : Holds v (p.plus q) (x+y) := by
  obtain ⟨l,hl,A,B,C⟩ := a
  obtain ⟨m,hm,D,E,F⟩ := b
  refine ⟨l++m,?_,?_,?_,?_⟩
  · intro t ht
    simp only [Pack.plus]
    rcases List.mem_append.mp ht with h|h
    · have := hl t h; omega
    · have := hm t h; omega
  all_goals simp only [Pack.plus,sum,Digits.norm,List.map_append,List.sum_append] at *; omega

theorem Holds.times (a : Holds v p x) (b : Holds v q y) : Holds v (p.times q) (x*y) := by
  obtain ⟨l,hl,A,B,C⟩ := a
  obtain ⟨m,hm,D,E,F⟩ := b
  refine ⟨cross l m,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    obtain ⟨h1,h2⟩ := hl u hu
    obtain ⟨h3,h4⟩ := hm s hs
    simp only [Pack.times,Mon.degree,Mon.product] at *
    omega
  · rw [show (p.times q).size = p.size*q.size from rfl,← A,← D]
    exact total_cross l m (fun t => t.coeff.natAbs) (fun t s => Int.natAbs_mul _ _)
  · rw [show (p.times q).data = p.data*q.data from rfl,← B,← E]
    apply total_cross l m (fun t => t.coeff * (base:ℤ)^t.index)
    intro t s
    have eq : (t.product s).index = t.index + s.index := by
      simp only [Mon.product,Mon.index]; ring
    rw [eq,pow_add]
    simp only [Mon.product]
    ring
  · rw [← C,← F]
    apply total_cross l m (fun t => t.coeff * Mon.weight v t)
    intro t s
    simp only [Mon.product,Mon.weight,pow_add]
    ring

theorem Holds.pow (a : Holds v p x) (n : ℕ) : Holds v (p.pow n) (x^n) := by
  induction n with
  | zero => simpa [Pack.pow,Pack.num] using num v 1
  | succ n ih => simpa [Pack.pow,Pack.times,pow_succ,mul_add] using ih.times a

theorem Holds.nonneg (a : Holds v p x) (hv : v.good) (h : p.ok = true) : 0 ≤ x := by
  simp only [Pack.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  obtain ⟨l,hl,hm,hp,rfl⟩ := a
  rw [← hm] at h3
  rw [← hp] at h4 h5
  refine checked Mon.coeff Mon.index l _ h3 ?_ ?_ ?_ h4 h5
  · intro t ht
    have := hl t ht
    unfold Mon.index Mon.degree at *
    omega
  · intro t _
    obtain ⟨u,g,i,j,k⟩ := hv
    unfold Mon.weight
    positivity
  · intro t ht s hs
    have := hl t ht
    have := hl s hs
    exact fun eq => Mon.ext_index (by omega) (by omega) (by omega) (by omega) eq v

end BookAudit.Kronecker
