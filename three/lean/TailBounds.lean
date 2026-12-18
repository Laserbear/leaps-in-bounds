import TailEval
import TailTestVertex
import TailTestBlue
import TailTestBare
import TailTestOne
import TailTestTwo
import Mathlib.Tactic.FinCases

/-! Insert the actual degrees and page counts into the rational simplices
by using integer coordinates with a common positive denominator. -/
namespace BookAudit.Tail
open BookAudit.Kronecker
variable {N : ℕ} {b : ℤ} {x y c h : ℤ}

theorem reverse_cost (N : ℕ) (x y c r : ℤ) : cost N x y c r = cost N y x c r := by
  unfold cost
  rw [Cubic.swap]
  ring

theorem vertex_bound (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5)
    (l : 0 ≤ h) (m : h ≤ x) (u : x ≤ b+6) : localTotal N x h < 0 := by
  let z : Key → ℤ := env (N:ℤ) x 0 0 h
  let a : Vec := ![h,x-h,b+6-x,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> simp [a] <;> omega
  have ht : Inside .vertex z a := by
    simp [Inside,amount,z,env,a]
    refine ⟨by omega,?_,?_⟩
    · rw [eq]; ring_nf; simp
    · rw [eq]; ring_nf; simp
  have e := valid verifiedVertex (a:=z) hn a ha ht
  change 0 ≤ (-eTotal (.key .n) (.key .x) (.key .h) - 1).val z at e
  rw [val_sub,val_neg,total_val _ _ _ _ N rfl] at e
  change 0 ≤ -localTotal N x h - 1 at e
  omega

theorem blue_bound (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5)
    (lx : x ≤ b+6) (ly : y ≤ b+6) (lo : 0 ≤ c)
    (cap : c ≤ x+y-(b+3)) : cost N x y c 0 ≤ 0 := by
  let z : Key → ℤ := env (N:ℤ) x y c 0
  let a : Vec := ![b+6-x,b+6-y,c,x+y-(b+3)-c]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> simp [a] <;> omega
  have ht : Inside .blue z a := by
    simp [Inside,amount,z,env,a]
    refine ⟨by omega,?_,?_,?_⟩ <;> rw [eq] <;> ring_nf; simp
  have e := valid verifiedBlue (a:=z) hn a ha ht
  change 0 ≤ (Expr.key .n * (-eCost (.key .n) (.key .x) (.key .y) (.key .c) 0)).val z at e
  rw [val_mul,val_neg,cost_val _ _ _ _ _ _ N rfl] at e
  change 0 ≤ (N:ℤ) * (-cost N x y c 0) at e
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right e (by omega))

theorem sorted_red (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5)
    (lo : 0 ≤ x) (xy : x ≤ y) (hi : y ≤ b+6) :
    cost N x y 0 1 ≤ P N x + P N y ∧ cost N x y 1 1 ≤ one N x y ∧
    cost N x y 2 1 ≤ two N x y := by
  let z : Key → ℤ := env (N:ℤ) x y 0 0
  let a : Vec := ![x,y-x,b+6-y,0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> simp [a] <;> omega
  have ht : Inside .red z a := by
    simp [Inside,amount,z,env,a]
    refine ⟨by omega,?_,?_⟩ <;> rw [eq] <;> ring_nf <;> simp
  have sad {p q : ℤ} (e : 0 ≤ (N:ℤ)*(p-q)) : q ≤ p :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right e (by omega))
  refine ⟨?_,?_,?_⟩
  · have e := valid verifiedBare (a:=z) hn a ha ht
    change 0 ≤ (Expr.key .n * (eP (.key .n) (.key .x) + eP (.key .n) (.key .y) -
      eCost (.key .n) (.key .x) (.key .y) 0 1)).val z at e
    rw [val_mul,val_sub,val_add,P_val,P_val,cost_val _ _ _ _ _ _ N rfl] at e
    exact sad e
  · have e := valid verifiedOne (a:=z) hn a ha ht
    change 0 ≤ (Expr.key .n * (eOne (.key .n) (.key .x) (.key .y) -
      eCost (.key .n) (.key .x) (.key .y) 1 1)).val z at e
    rw [val_mul,val_sub,one_val,cost_val _ _ _ _ _ _ N rfl] at e
    exact sad e
  · have e := valid verifiedTwo (a:=z) hn a ha ht
    change 0 ≤ (Expr.key .n * (eTwo (.key .n) (.key .x) (.key .y) -
      eCost (.key .n) (.key .x) (.key .y) 2 1)).val z at e
    rw [val_mul,val_sub,two_val,cost_val _ _ _ _ _ _ N rfl] at e
    exact sad e

theorem red_bound (hn : 97 ≤ (N:ℤ)) (eq : (N:ℤ) = 2*b+5)
    (xx : 0 ≤ x) (yy : 0 ≤ y) (lx : x ≤ b+6) (ly : y ≤ b+6) :
    cost N x y 0 1 ≤ P N x + P N y ∧ cost N x y 1 1 ≤ one N x y ∧
    cost N x y 2 1 ≤ two N x y := by
  rcases le_total x y with le|le
  · exact sorted_red hn eq xx le ly
  rw [reverse_cost N x y 0 1,reverse_cost N x y 1 1,reverse_cost N x y 2 1,add_comm (P N x)]
  have hh := sorted_red hn eq yy le lx
  unfold one two at *
  rwa [add_comm x y]

#print axioms red_bound
#print axioms blue_bound
#print axioms vertex_bound

end BookAudit.Tail
