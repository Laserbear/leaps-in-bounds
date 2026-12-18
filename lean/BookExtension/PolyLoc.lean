import BookExtension.Poly

/-! Single-vertex squares weighted by the unused capacity of an edge. -/
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted
namespace BookExtension.Flags
set_option maxHeartbeats 1500000
variable {N t : ℕ} {A : Mat N} {r b u v : ℤ} {p : Ray}
  {xs ys zs ws vs : List ℕ} {es fs gs hs : List (List ℕ)}

def locQuad (p : Ray) (t z : ℕ) (e : Cap) (w : ℕ) (x y k : ℕ) : Quad :=
  let C := room t p.r p.b z e.i e.j
  let c := inc p t z e.i e.j
  let I := makes t z e.i e.j
  let D := (p.n:ℤ)-t
  let a := weight w x
  let d := weight w y
  qprod (C-I x-I y-(D-2)*I k) (c-p.dn*I k)
    (a*a+(D-1)*a*d) (p.dn*a*d)

theorem eval_locQuad (al : Along p N r b u v) (e : Cap) (z w x y k : ℕ) :
    evaluate u v (locQuad p t z e w x y k) =
      u * loc ((N:ℤ)-t) (allowance p u v t z e.i e.j)
        (fun i => u*makes t z e.i e.j i) (weight w) x y k := by
  let I := makes t z e.i e.j
  let D := (p.n:ℤ)-t
  let a := weight w x
  let d := weight w y
  let C := room t p.r p.b z e.i e.j
  let c := inc p t z e.i e.j
  let D' := (N:ℤ)-t
  have eq : u*D+v*p.dn = u*D' := along_count al t
  have left : u*(C-I x-I y-(D-2)*I k)+v*(c-p.dn*I k) =
      u*C+v*c-u*I x-u*I y-(D'-2)*(u*I k) := by linear_combination (-I k)*eq
  have right : u*(a*a+(D-1)*a*d)+v*(p.dn*a*d) =
      u*(a*a+(D'-1)*a*d) := by linear_combination a*d*eq
  rw [locQuad,eval_prod,left,right]
  unfold allowance loc
  change (_ : ℤ) * (u * _) = u * (_ * _)
  exact (mul_left_comm _ _ _)

theorem locQuad_nn (h : Avoiding r b A) (al : Along p N r b u v)
    (lt : t+2≤N) {z : ℕ} {e : Cap} (w : ℕ) (ok : e.i < e.j ∧ e.j < t) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ k ∈ range (2^(t+2)),
      evaluate u v (locQuad p t z e w x (y/2) (k/2/2)) *
        count A (ins (ins (ins (matrix t z) x) y) k) := by
  let i : Fin t := ⟨e.i,by omega⟩
  let j : Fin t := ⟨e.j,ok.2⟩
  have ne : i ≠ j := fun eq => ok.1.ne (congrArg Fin.val eq)
  simp only [eval_locQuad al,mul_assoc,←mul_sum]
  apply mul_nonneg al.pos.le
  rw [triple h]
  apply select_nn
  intro f hf
  rw [←spare_card hf.1,sum_loc]
  have card := spare_card hf.1
  exact mul_nonneg (mul_nonneg (by omega) (sub_nonneg.mpr (room_for (z:=z) (i:=i) (j:=j) h al hf ne)))
    (mul_nonneg (by omega) (sq_nonneg _))

def locQuads (p : Ray) (t z : ℕ) : List (Cap × ℕ) → ℕ → ℕ → ℕ → Quad
  | [],_,_,_ => qzero
  | (e,w)::l,x,y,k => qplus (qscale e.a (locQuad p t z e w x y k)) (locQuads p t z l x y k)

theorem locQuads_nn (h : Avoiding r b A) (al : Along p N r b u v)
    (lt : t+2≤N) {z : ℕ} {l : List (Cap × ℕ)} (ok : admissible t (l.map Prod.fst) = true) :
    0 ≤ ∑ x ∈ range (2^t), ∑ y ∈ range (2^(t+1)), ∑ k ∈ range (2^(t+2)),
      evaluate u v (locQuads p t z l x (y/2) (k/2/2)) *
        count A (ins (ins (ins (matrix t z) x) y) k) := by
  induction l with
  | nil => simp [locQuads,eval_zero]
  | cons item l ih =>
    obtain ⟨e,w⟩ := item
    have he := of_decide_eq_true (List.all_eq_true.mp ok e (by simp))
    have hl : admissible t (l.map Prod.fst) = true := List.all_eq_true.mpr
      fun d hd => List.all_eq_true.mp ok d (by simp [hd])
    simp only [locQuads,eval_plus,eval_scale,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (locQuad_nn h al lt w he)) (ih hl)

def packQ3 (t : ℕ) (fs gs : List (List ℕ)) (ed : List ℕ) (f : ℕ → ℕ → ℕ → Quad) : BookPoly :=
  ⟨triplePack t fs gs ed (fun i j k => (f i j k).lo),
   triplePack t fs gs ed (fun i j k => (f i j k).mid),
   triplePack t fs gs ed (fun i j k => (f i j k).hi)⟩

theorem loc_along (h : Avoiding r b A) (al : Along p N r b u v)
    (lt : t+2<16) (card : t+2≤N)
    (e : valid t r xs ys es) (e' : valid (t+1) r ys zs fs) (e'' : valid (t+2) r zs ws gs)
    {i : ℕ} (hi : i < xs.length) {l : List (Cap × ℕ)} (ok : admissible t (l.map Prod.fst) = true) :
    ValidPoly (freq A (t+3) ws) u v
      (packQ3 t fs gs (es[i]?.getD []) (locQuads p t (get xs i) l)) := by
  let f := locQuads p t (get xs i) l
  refine ⟨_,_,_,triplePack_eq h lt e e' e'' hi (fun x y k => (f x y k).lo),
    triplePack_eq h lt e e' e'' hi (fun x y k => (f x y k).mid),
    triplePack_eq h lt e e' e'' hi (fun x y k => (f x y k).hi),?_⟩
  have a := locQuads_nn (z:=get xs i) h al card ok
  simp only [f,evaluate,add_mul,sum_add_distrib,mul_assoc,←mul_sum,neg_mul,
    sum_neg_distrib] at a ⊢
  linarith only [a]

end BookExtension.Flags
