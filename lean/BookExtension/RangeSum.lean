import BookExtension.Prefixes

namespace BookExtension.Flags

/-- Sum a contiguous block, carrying along the previous partial total. -/
def segment (f : ℕ → Packet) (s : ℕ) : ℕ → Packet
  | 0 => blank
  | n+1 => plus (segment f s n) (f (s+n))

theorem plus_assoc (a b c : Packet) : plus (plus a b) c = plus a (plus b c) := by
  simp only [plus, add_assoc]

theorem catPart {f : ℕ → Packet} {s n : ℕ} {p q : Packet}
    (a : combine f s = p) (b : segment f s n = q) : combine f (s+n) = plus p q := by
  subst p q
  induction n with
  | zero => simp [segment,plus,blank]
  | succ n ih => rw [←Nat.add_assoc,combine,ih,segment,plus_assoc]

end BookExtension.Flags
