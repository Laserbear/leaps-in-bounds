import BookExtension.RangeSum

/-! Store both endpoints of each interval as numerals. Checking their small
arithmetic identities separately lets the kernel match the partial sums
without reducing the large summands when it compares endpoints. -/
namespace BookExtension.Flags

theorem joinAt (s n d : ℕ) (h : s+n = d) {f : ℕ → Packet} {p q : Packet}
    (a : combine f s = p) (b : segment f s n = q) : combine f d = plus p q := by
  subst d
  exact catPart a b

theorem growAt (n d : ℕ) (h : n+1 = d) {f : ℕ → Packet} {p q : Packet}
    (a : combine f n = p) (b : f n = q) : combine f d = plus p q := by
  subst d
  exact appendPack a b

end BookExtension.Flags
