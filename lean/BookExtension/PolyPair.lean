import BookExtension.Poly

/-! Squares of sums indexed by unordered pairs of extra vertices. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace BookExtension.Flags
set_option maxHeartbeats 1500000
variable {N t : ℕ} {A : Mat N} {r b u v : ℤ} {p : Ray}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

def costQuad (D d a b c e : ℤ) : Quad :=
  ⟨pairCost D a b c e, a*(2*d*(b+c)+d*(2*D-5)*e), a*d*d*e⟩

theorem eval_costQuad {D d Y : ℤ} (rel : u*D + v*d = u*Y) (a b c e : ℤ) :
    evaluate u v (costQuad D d a b c e) = u^2*pairCost Y a b c e := by
  simp only [evaluate,costQuad,pairCost]
  linear_combination (a*(2*u*(b+c)+(u*D+v*d+u*Y-5*u)*e))*rel

def twoQuad (p : Ray) (t w x y z a : ℕ) : Quad :=
  costQuad ((p.n:ℤ)-t) p.dn
    (weight w (linkIndex t x (y/2) (y%2)))
    (weight w (linkIndex t x (z/2/2) (z/2%2)))
    (weight w (linkIndex t (y/2) (z/2/2) (z%2)))
    (weight w (linkIndex t (z/2/2) (a/2/2/2) (a%2)))

def twoQuads (p : Ray) (t : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Quad
  | [],_,_,_,_ => qzero
  | (c,w)::l,x,y,z,a => qplus (qscale c (twoQuad p t w x y z a)) (twoQuads p t l x y z a)

theorem eval_twoQuads (al : Along p N r b u v) (l : List (ℕ × ℕ)) (x y z a : ℕ) :
    evaluate u v (twoQuads p t l x y z a) = u^2 * pairTerms N t l x y z a := by
  induction l with
  | nil => simp [twoQuads,eval_zero,pairTerms]
  | cons item l ih =>
    obtain ⟨c,w⟩ := item
    rw [twoQuads,eval_plus,eval_scale,twoQuad,eval_costQuad (along_count al t),ih,
      pairTerms,quartet,mul_add,mul_left_comm (c:ℤ)]

def packQ4 (t : ℕ) (fs gs hs : List (List ℕ)) (ed : List ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → Quad) : BookPoly :=
  ⟨fourPack t fs gs hs ed (fun i j k l => (f i j k l).lo),
   fourPack t fs gs hs ed (fun i j k l => (f i j k l).mid),
   fourPack t fs gs hs ed (fun i j k l => (f i j k l).hi)⟩

theorem pair_along (h : Avoiding r b A) (al : Along p N r b u v)
    (lt : t+3 < 16) (card : t+3 ≤ N)
    (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs) (e'' : valid (t+2) r zs ws gs)
    (e''' : valid (t+3) r ws vs hs) {i : ℕ} (hi : i < xs.length) (l : List (ℕ × ℕ)) :
    ValidPoly (freq A (t+4) vs) u v
      (packQ4 t fs gs hs (es[i]?.getD []) (twoQuads p t l)) := by
  let f := twoQuads p t l
  refine ⟨_,_,_,fourPack_eq h lt e e' e'' e''' hi (fun x y z w => (f x y z w).lo),
    fourPack_eq h lt e e' e'' e''' hi (fun x y z w => (f x y z w).mid),
    fourPack_eq h lt e e' e'' e''' hi (fun x y z w => (f x y z w).hi),?_⟩
  have a := mul_nonneg (sq_nonneg u) (pairTerms_nn h card (matrix t (get xs i)) l)
  have rel : fourCount A (matrix t (get xs i)) (fun x y z w => evaluate u v (f x y z w)) =
      u^2 * fourCount A (matrix t (get xs i)) (pairTerms N t l) := by
    simp only [f,fourCount,eval_twoQuads al,mul_assoc,←mul_sum]
  rw [←rel] at a
  simp only [f,fourCount,evaluate,add_mul,sum_add_distrib,mul_assoc,←mul_sum] at a ⊢
  linarith only [a]

end BookExtension.Flags
