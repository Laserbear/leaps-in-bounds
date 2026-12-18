import TailCharges

/-! Integer charges and expressions checked on the five domains. -/
namespace BookAudit.Tail
open BookAudit.Kronecker

def form (n : ℤ) : Cubic.Form where
  coord d t := 6 - 5*d + (if t = -1 then -6*n else 5*n*t)
  wt _ := 27000

def fee (n x y c r : ℤ) :=
  (if r = 1 then R n x else B n x) + T n x * (c - r*(y-1))

def cost (N : ℕ) (x y c r : ℤ) :=
  2*Cubic.entry (form N) N x y c r - fee N x y c r - fee N y x c r

def vertex (N : ℕ) (x : ℤ) :=
  Cubic.diag (form N) N x + ((N:ℤ)-1-x)*B N x + x*R N x

def localTotal (N : ℕ) (x h : ℤ) :=
  vertex N x + h*P N x + ((N:ℤ)-1-h*(h-1))*H N

def one (n x y : ℤ) := L n * (3*(x+y)-2*n-6)

def two (n x y : ℤ) :=
  2 * L n * (3*(x+y)-2*n-12) + U n * (2*(x+y)-n-15)

def coord (n d : Expr) (t : ℤ) := 6 - 5*d + (if t = -1 then -6*n else 5*n*Expr.lit t)

def prod (n x y : Expr) (k : ℕ) (a b : ℤ) := (coord n x a * coord n y b)^k

def power (n x y c : Expr) (r : ℤ) (k : ℕ) : Expr :=
  let f := prod n x y k
  c*f 1 1 + (x-c-.lit r)*f 1 0 + (y-c-.lit r)*f 0 1 +
    (n-2-x-y+c+2*.lit r)*f 0 0 + f (-1) r + f r (-1)

def self (n x : Expr) (k : ℕ) :=
  let f := prod n x x k
  x*f 1 1 + (n-1-x)*f 0 0 + f (-1) (-1)

def cubic (p : ℕ → Expr) := (p 1)^3 - 3*p 1*p 2 + 2*p 3
def pair (n x y c : Expr) (r : ℤ) := 27000*27000*cubic (power n x y c r)
def diagonal (n x : Expr) := 27000*27000*cubic (self n x)

def eFee (n x y c : Expr) (r : ℤ) :=
  (if r = 1 then eR n x else eB n x) + eT n x * (c - .lit r*(y-1))

def eCost (n x y c : Expr) (r : ℤ) :=
  2*pair n x y c r - eFee n x y c r - eFee n y x c r

def eTotal (n x h : Expr) :=
  diagonal n x + (n-1-x)*eB n x + x*eR n x + h*eP n x + (n-1-h*(h-1))*eH n

def eOne (n x y : Expr) := eL n * (3*(x+y)-2*n-6)
def eTwo (n x y : Expr) :=
  2*eL n * (3*(x+y)-2*n-12) + eU n * (2*(x+y)-n-15)

private abbrev n : Expr := .key .n
private abbrev x : Expr := .key .x
private abbrev y : Expr := .key .y
private abbrev c : Expr := .key .c
private abbrev h : Expr := .key .h

def testVertex := -eTotal n x h - 1
def testBlue := n * (-eCost n x y c 0)
def testBare := n * (eP n x + eP n y - eCost n x y 0 1)
def testOne := n * (eOne n x y - eCost n x y 1 1)
def testTwo := n * (eTwo n x y - eCost n x y 2 1)

end BookAudit.Tail
