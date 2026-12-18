import TailCosts

/-! Evaluate the expressions in the discharging inequalities as actual
diagonal and off-diagonal entries of the cubic Gram kernel. -/
namespace BookAudit.Tail
open BookAudit.Kronecker

variable (z : Key → ℤ) (n x y c : Expr) (r : ℤ)

@[simp] theorem coord_val (t : ℤ) :
    (coord n x t).val z = (form (n.val z)).coord (x.val z) t := by
  unfold coord form
  by_cases h : t = -1 <;> simp [h] <;> rfl

@[simp] theorem prod_val (k : ℕ) (a b : ℤ) :
    (prod n x y k a b).val z = Cubic.product (form (n.val z)) (x.val z) (y.val z) k a b := by
  simp only [prod,val_pow,val_mul,coord_val,Cubic.product]

@[simp] theorem cubic_val (p : ℕ → Expr) :
    (cubic p).val z = Cubic.third ((p 1).val z) ((p 2).val z) ((p 3).val z) := by
  simp only [cubic,val_sub,val_add,val_mul,val_pow,Cubic.third]
  rfl

@[simp] theorem fee_val :
    (eFee n x y c r).val z = fee (n.val z) (x.val z) (y.val z) (c.val z) r := by
  unfold eFee fee
  split_ifs <;> simp only [val_add,val_mul,val_sub,val_lit,R_val,B_val,T_val] <;> rfl

theorem power_val (N : ℕ) (hn : n.val z = (N:ℤ)) (k : ℕ) :
    (power n x y c r k).val z =
      Cubic.count N (Cubic.product (form N) (x.val z) (y.val z) k)
        (x.val z) (y.val z) (c.val z) r := by
  simp only [power,Cubic.count,val_add,val_mul,val_sub,prod_val,hn,val_lit]
  rfl

theorem self_val (N : ℕ) (hn : n.val z = (N:ℤ)) (k : ℕ) :
    (self n x k).val z = Cubic.self N (Cubic.product (form N) (x.val z) (x.val z) k)
      (x.val z) := by
  simp only [self,Cubic.self,val_add,val_mul,val_sub,prod_val,hn]
  rfl

theorem pair_val (N : ℕ) (hn : n.val z = (N:ℤ)) :
    (pair n x y c r).val z = Cubic.entry (form N) N (x.val z) (y.val z) (c.val z) r := by
  simp only [pair,Cubic.entry,val_mul,cubic_val,power_val z n x y c r N hn]
  rfl

theorem diagonal_val (N : ℕ) (hn : n.val z = (N:ℤ)) :
    (diagonal n x).val z = Cubic.diag (form N) N (x.val z) := by
  simp only [diagonal,Cubic.diag,val_mul,cubic_val,self_val z n x N hn]
  rfl

theorem cost_val (N : ℕ) (hn : n.val z = (N:ℤ)) :
    (eCost n x y c r).val z = cost N (x.val z) (y.val z) (c.val z) r := by
  simp only [eCost,val_sub,val_mul,pair_val z n x y c r N hn,fee_val,hn,cost]
  rfl

theorem total_val (h : Expr) (N : ℕ) (hn : n.val z = (N:ℤ)) :
    (eTotal n x h).val z = localTotal N (x.val z) (h.val z) := by
  simp only [eTotal,val_add,val_sub,val_mul,diagonal_val z n x N hn,
    B_val,R_val,P_val,H_val,hn,localTotal,vertex]
  rfl

@[simp] theorem one_val : (eOne n x y).val z = one (n.val z) (x.val z) (y.val z) := by
  simp only [eOne,val_add,val_sub,val_mul,L_val,one]
  rfl

@[simp] theorem two_val : (eTwo n x y).val z = two (n.val z) (x.val z) (y.val z) := by
  simp only [eTwo,val_add,val_sub,val_mul,L_val,U_val,two]
  rfl

end BookAudit.Tail
