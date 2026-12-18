import BookExtension.Poly

/-! Products of two capacities with varying book sizes. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace BookExtension.Flags
set_option maxHeartbeats 1500000
variable {N t : ℕ} {A : Mat N} {r b u v : ℤ} {p : Ray}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

def prodQuad (p : Ray) (t z : ℕ) (e : DoubleCap) (x y : ℕ) : Quad :=
  let C := room t p.r p.b z e.i e.j
  let c := inc p t z e.i e.j
  let H := room t p.r p.b z e.a e.c
  let h := inc p t z e.a e.c
  let I := makes t z e.i e.j x
  let J := makes t z e.a e.c x
  let K := makes t z e.a e.c y
  let D := (p.n:ℤ)-t
  qplus (qprod C c (H-D*J) (h-p.dn*J))
    (qprod (D*I) (p.dn*I) (J+(D-1)*K-H) (p.dn*K-h))

theorem eval_prodQuad (al : Along p N r b u v) (e : DoubleCap) (z x y : ℕ) :
    evaluate u v (prodQuad p t z e x y) =
      productRow ((N:ℤ)-t) (allowance p u v t z e.i e.j) (allowance p u v t z e.a e.c)
        (fun i => u*makes t z e.i e.j i) (fun i => u*makes t z e.a e.c i) x y := by
  let I := makes t z e.i e.j x
  let J := makes t z e.a e.c x
  let K := makes t z e.a e.c y
  let C := room t p.r p.b z e.i e.j
  let H := room t p.r p.b z e.a e.c
  let D := (p.n:ℤ)-t
  let d := (N:ℤ)-t
  let a := inc p t z e.i e.j
  let b' := inc p t z e.a e.c
  simp only [prodQuad,eval_plus,eval_prod,productRow,allowance]
  have rel : u*D+v*p.dn=u*d := along_count al t
  linear_combination (-(u*C+v*a)*J+I*(u*J-u*H-v*b'+(u*D+v*p.dn+u*d-u)*K)) * rel

theorem prodQuad_nn (h : Avoiding r b A) (al : Along p N r b u v)
    (lt : t<N) {z : ℕ} {e : DoubleCap}
    (ok : e.i < e.j ∧ e.j < t ∧ e.a < e.c ∧ e.c < t) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
      evaluate u v (prodQuad p t z e x (y/2)) *
        count A (ins (ins (matrix t z) x) y) := by
  let i : Fin t := ⟨e.i,by omega⟩
  let j : Fin t := ⟨e.j,ok.2.1⟩
  let a : Fin t := ⟨e.a,by omega⟩
  let c : Fin t := ⟨e.c,ok.2.2.2⟩
  have ne : i ≠ j := fun eq => ok.1.ne (congrArg Fin.val eq)
  have ne' : a ≠ c := fun eq => ok.2.2.1.ne (congrArg Fin.val eq)
  let X := fun x => u*makes t z e.i e.j x
  let Y := fun x => u*makes t z e.a e.c x
  let C := allowance p u v t z e.i e.j
  let D := allowance p u v t z e.a e.c
  let ff := productRow ((N:ℤ)-t) C D X Y
  have ps : 0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ff x (y/2) *
      count A (ins (ins (matrix t z) x) y) := by
    rw [double h (matrix t z) ff]
    apply select_nn
    intro f hf
    have left : 0 ≤ C - ∑ x ∈ spare f, X (mask A f x) := sub_nonneg.mpr (room_for (z:=z) (i:=i) (j:=j) h al hf ne)
    have right : 0 ≤ D - ∑ x ∈ spare f, Y (mask A f x) := sub_nonneg.mpr (room_for (z:=z) (i:=a) (j:=c) h al hf ne')
    have card := spare_card hf.1
    have nn : 0 ≤ ((spare f).card:ℤ)*((spare f).card-1:ℤ) := mul_nonneg (by omega) (by omega)
    unfold ff
    rw [←card,sum_product (spare f) (mask A f) C D X Y]
    exact mul_nonneg (mul_nonneg nn left) right
  simp only [eval_prodQuad al]
  exact ps

def prodQuads (p : Ray) (t z : ℕ) : List DoubleCap → ℕ → ℕ → Quad
  | [],_,_ => qzero
  | e::l,x,y => qplus (qscale e.factor (prodQuad p t z e x y)) (prodQuads p t z l x y)

theorem prodQuads_nn (h : Avoiding r b A) (al : Along p N r b u v)
    (lt : t<N) {z : ℕ} {l : List DoubleCap} (ok : enabled t l = true) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)),
      evaluate u v (prodQuads p t z l x (y/2)) *
        count A (ins (ins (matrix t z) x) y) := by
  induction l with
  | nil => simp [prodQuads,eval_zero]
  | cons e l ih =>
    have he := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have hl : enabled t l = true := List.all_eq_true.mpr
      fun d hd => List.all_eq_true.mp ok d (by simp [hd])
    simp only [prodQuads,eval_plus,eval_scale,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (prodQuad_nn h al lt he)) (ih hl)

def packQ2 (t : ℕ) (fs : List (List ℕ)) (ed : List ℕ) (f : ℕ → ℕ → Quad) : BookPoly :=
  ⟨squarePack t fs ed (fun i j => (f i j).lo),
   squarePack t fs ed (fun i j => (f i j).mid),
   squarePack t fs ed (fun i j => (f i j).hi)⟩

theorem prod_along (h : Avoiding r b A) (al : Along p N r b u v)
    (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs)
    {i : ℕ} (hi : i < xs.length) (lt : t < N) {l : List DoubleCap} (ok : enabled t l = true) :
    ValidPoly (freq A (t+2) zs) u v
      (packQ2 t fs (es[i]?.getD []) (prodQuads p t (get xs i) l)) := by
  let f := prodQuads p t (get xs i) l
  refine ⟨_,_,_,squarePack_eq h e e' hi (fun x y => (f x y).lo),
    squarePack_eq h e e' hi (fun x y => (f x y).mid),
    squarePack_eq h e e' hi (fun x y => (f x y).hi),?_⟩
  have a := prodQuads_nn (z:=get xs i) h al lt ok
  simp only [f,evaluate,add_mul,sum_add_distrib,mul_assoc,←mul_sum,neg_mul,
    sum_neg_distrib] at a ⊢
  linarith only [a]

end BookExtension.Flags
