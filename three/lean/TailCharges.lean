import TailDomains

/-! The integer coefficients. The letter U here is half of U in the
JSON file to write the bound on a double side with no fractions. -/
namespace BookAudit.Tail
open BookAudit.Kronecker

def B (n x : ℤ) : ℤ :=
  15625 * (
    (1168837*n+140016617)*n^8 +
    (510033*n+678291749)*n^7*(3*x-n)^1 +
    ((-4982359)*n+(-566376322))*n^6*(3*x-n)^2 +
    (1911977*n+(-636320852))*n^5*(3*x-n)^3 +
    (6224398*n+467960193)*n^4*(3*x-n)^4)

def eB (n x : Expr) : Expr :=
  15625 * (
    (1168837*n+140016617)*n^8 +
    (510033*n+678291749)*n^7*(3*x-n)^1 +
    ((-4982359)*n+(-566376322))*n^6*(3*x-n)^2 +
    (1911977*n+(-636320852))*n^5*(3*x-n)^3 +
    (6224398*n+467960193)*n^4*(3*x-n)^4)

@[simp] theorem B_val (z : Key → ℤ) (n x : Expr) :
    (eB n x).val z = B (n.val z) (x.val z) := by
  simp [eB,B]
  rfl

def R (n x : ℤ) : ℤ :=
  15625 * (
    ((-2500885)*n+(-290912661))*n^8 +
    (1429719*n+(-830957772))*n^7*(3*x-n)^1 +
    (6574307*n+2881406904)*n^6*(3*x-n)^2 +
    ((-14304967)*n+(-2240752035))*n^5*(3*x-n)^3 +
    (9754930*n+(-112724014))*n^4*(3*x-n)^4)

def eR (n x : Expr) : Expr :=
  15625 * (
    ((-2500885)*n+(-290912661))*n^8 +
    (1429719*n+(-830957772))*n^7*(3*x-n)^1 +
    (6574307*n+2881406904)*n^6*(3*x-n)^2 +
    ((-14304967)*n+(-2240752035))*n^5*(3*x-n)^3 +
    (9754930*n+(-112724014))*n^4*(3*x-n)^4)

@[simp] theorem R_val (z : Key → ℤ) (n x : Expr) :
    (eR n x).val z = R (n.val z) (x.val z) := by
  simp [eR,R]
  rfl

def T (n x : ℤ) : ℤ :=
  15625 * (
    ((-5943197)*n+(-946060573))*n^7 +
    (40774516*n+(-447242790))*n^6*(3*x-n)^1 +
    (33660979*n+4054658378)*n^5*(3*x-n)^2 +
    ((-13135197)*n+(-1624269708))*n^4*(3*x-n)^3)

def eT (n x : Expr) : Expr :=
  15625 * (
    ((-5943197)*n+(-946060573))*n^7 +
    (40774516*n+(-447242790))*n^6*(3*x-n)^1 +
    (33660979*n+4054658378)*n^5*(3*x-n)^2 +
    ((-13135197)*n+(-1624269708))*n^4*(3*x-n)^3)

@[simp] theorem T_val (z : Key → ℤ) (n x : Expr) :
    (eT n x).val z = T (n.val z) (x.val z) := by
  simp [eT,T]
  rfl

def P (n x : ℤ) : ℤ :=
  15625 * (
    (436351*n+(-55015832))*n^8 +
    (2598215*n+(-224851908))*n^7*(3*x-n)^1 +
    ((-2636527)*n+437080311)*n^6*(3*x-n)^2)

def eP (n x : Expr) : Expr :=
  15625 * (
    (436351*n+(-55015832))*n^8 +
    (2598215*n+(-224851908))*n^7*(3*x-n)^1 +
    ((-2636527)*n+437080311)*n^6*(3*x-n)^2)

@[simp] theorem P_val (z : Key → ℤ) (n x : Expr) :
    (eP n x).val z = P (n.val z) (x.val z) := by
  simp [eP,P]
  rfl

def H (n : ℤ) : ℤ :=
  15625 * (
    1139418*n*n^7)

def eH (n : Expr) : Expr :=
  15625 * (
    1139418*n*n^7)

@[simp] theorem H_val (z : Key → ℤ) (n : Expr) :
    (eH n).val z = H (n.val z) := by
  simp [eH,H]
  rfl

def L (n : ℤ) : ℤ :=
  15625 * (
    (2823668*n+76727224)*n^7)

def eL (n : Expr) : Expr :=
  15625 * (
    (2823668*n+76727224)*n^7)

@[simp] theorem L_val (z : Key → ℤ) (n : Expr) :
    (eL n).val z = L (n.val z) := by
  simp [eL,L]
  rfl

def U (n : ℤ) : ℤ :=
  15625 * (
    991363042*n^7)

def eU (n : Expr) : Expr :=
  15625 * (
    991363042*n^7)

@[simp] theorem U_val (z : Key → ℤ) (n : Expr) :
    (eU n).val z = U (n.val z) := by
  simp [eU,U]
  rfl

end BookAudit.Tail
