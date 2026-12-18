import BookExtension.Extra

/-! Homogeneous quadratic linear combinations of rooted flag inequalities.
The three coordinates are the coefficients of u², uv and v². -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace BookExtension.Flags
set_option maxHeartbeats 1500000
variable {N t : ℕ} {A : Mat N} {r b u v : ℤ} {p : Ray}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

structure Coef (α : Type) where
  lo : α
  mid : α
  hi : α
  deriving DecidableEq

abbrev Quad := Coef ℤ
abbrev BookPoly := Coef Packet

def evaluate (u v : ℤ) (x : Quad) := u^2*x.lo+u*v*x.mid+v^2*x.hi
def qplus (x y : Quad) : Quad := ⟨x.lo+y.lo,x.mid+y.mid,x.hi+y.hi⟩
def qscale (c : ℤ) (x : Quad) : Quad := ⟨c*x.lo,c*x.mid,c*x.hi⟩
def qprod (a p b q : ℤ) : Quad := ⟨a*b,a*q+p*b,p*q⟩
def qzero : Quad := ⟨0,0,0⟩

theorem eval_zero : evaluate u v qzero = 0 := by simp [evaluate,qzero]
theorem eval_plus (x y) : evaluate u v (qplus x y) = evaluate u v x + evaluate u v y := by
  simp only [evaluate,qplus];ring
theorem eval_scale (c x) : evaluate u v (qscale c x) = c*evaluate u v x := by
  simp only [evaluate,qscale];ring
theorem eval_prod (a p b q) : evaluate u v (qprod a p b q) = (u*a+v*p)*(u*b+v*q) := by
  simp only [evaluate,qprod];ring

def qjoin (P Q : BookPoly) : BookPoly := ⟨plus P.lo Q.lo, plus P.mid Q.mid, plus P.hi Q.hi⟩
def qleft (P : Pair) : BookPoly := ⟨P.val,P.gain,blank⟩
def qright (P : Pair) : BookPoly := ⟨blank,P.val,P.gain⟩

def ValidPoly (F : ℕ → ℤ) (u v : ℤ) (P : BookPoly) : Prop :=
  ∃ a b c, Represents F P.lo a ∧ Represents F P.mid b ∧ Represents F P.hi c ∧
    u^2*a+u*v*b+v^2*c ≤ 0

variable {F : ℕ → ℤ} {P Q : BookPoly} {R : Pair}

theorem Balanced.leftPoly (a : Balanced F u v R) (hu : 0 < u) :
    ValidPoly F u v (qleft R) := by
  obtain ⟨x,y,hx,hy,e⟩ := a
  exact ⟨x,y,0,hx,hy,Represents.blank F,by linarith only [mul_nonpos_of_nonneg_of_nonpos hu.le e]⟩

theorem Balanced.rightPoly (a : Balanced F u v R) (hv : 0 ≤ v) :
    ValidPoly F u v (qright R) := by
  obtain ⟨x,y,hx,hy,e⟩ := a
  exact ⟨0,x,y,Represents.blank F,hx,hy,by linarith only [mul_nonpos_of_nonneg_of_nonpos hv e]⟩

theorem ValidPoly.add (a : ValidPoly F u v P) (b : ValidPoly F u v Q) :
    ValidPoly F u v (qjoin P Q) := by
  obtain ⟨x,y,z,xx,yy,zz,h⟩ := a
  obtain ⟨l,m,n,ll,mm,nn,g⟩ := b
  exact ⟨x+l,y+m,z+n,xx.plus ll,yy.plus mm,zz.plus nn,by linarith only [h,g]⟩

theorem ValidPoly.impossible {d : ℕ} (a : ValidPoly F u v P) (pu : 0 < u) (pv : 0 ≤ v)
    (nn : ∀ i, 0 ≤ F i) (zero : F 0 = 0) (lim : d < 65536)
    (pos : ∃ i, i < d ∧ 0 < F (i+1))
    (start : approved (plus P.lo (reserved d)) = true)
    (mid : approved P.mid = true) (last : approved P.hi = true) : False := by
  obtain ⟨x,y,z,xx,yy,zz,h⟩ := a
  have b := mul_nonneg (mul_nonneg pu.le pv) (yy.read nn mid)
  have c := mul_nonneg (sq_nonneg v) (zz.read nn last)
  have hx : x ≤ 0 := le_of_mul_le_mul_left (show u^2*x ≤ u^2*0 by rw [mul_zero];omega)
    (pow_pos pu _)
  exact conclude ⟨_,hx,xx⟩ nn zero lim pos start

def inc (p : Ray) (t z i j : ℕ) :=
  if atBit t z i j = 1 then p.dr else p.db

def allowance (p : Ray) (u v : ℤ) (t z i j : ℕ) :=
  u * room t p.r p.b z i j + v*inc p t z i j

theorem room_for (h : Avoiding r b A) (al : Along p N r b u v)
    {z : ℕ} {f : Fin t → Fin N} (hf : Fits A (matrix t z) f) {i j : Fin t} (ne : i ≠ j) :
    (∑ x ∈ spare f, u*makes t z i j (mask A f x)) ≤ allowance p u v t z i j := by
  rw [←mul_sum]
  have a : ∑ x ∈ spare f, makes t z i j (mask A f x) ≤ room t r b z i j := by
    rw [room_eq];exact remaining h hf ne
  refine (mul_le_mul_of_nonneg_left a al.pos.le).trans ?_
  unfold allowance room inc
  by_cases c : atBit t z i j = 1
  · simp only [ite_eq_left c];linarith only [al.red]
  simp only [ite_eq_right c];linarith only [al.blue]

theorem along_count (al : Along p N r b u v) (t : ℕ) :
    u*((p.n:ℤ)-t)+v*p.dn = u*((N:ℤ)-t) := by linarith only [al.size]

end BookExtension.Flags
