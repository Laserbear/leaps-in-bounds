import BookExtension.Lower
import BookExtension.RayTenPart0
import BookExtension.RayTenPart1
import BookExtension.RayTenPart2
import BookExtension.RayTenPart3
import BookExtension.RayTenPart4
import BookExtension.RayTenPart5

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

open LeapsInBounds.BookRamsey

theorem excludeTen {N : ℕ} {r : ℤ} {b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayTen N r b u v) (hn : 6 ≤ N) : False := by
  have all : Balanced (freq A 6 S5_6) u v (pairPlus (pairPlus pairTen_0 (pairPlus pairTen_1 pairTen_2)) (pairPlus pairTen_3 (pairPlus pairTen_4 pairTen_5))) :=
    (Balanced.add (Balanced.add (balTen_0 h q)
    (Balanced.add (balTen_1 h q)
    (balTen_2 h q (by omega))))
    (Balanced.add (balTen_3 h q (by omega))
    (Balanced.add (balTen_4 h q (by omega))
    (balTen_5 h q (by omega)))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply Balanced.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel

theorem upperTen (m s : ℕ) (hs : 13 ≤ s)
    (bound : 10 * m + 13 ≤ 1 * s + 10) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeTen h (u:=10) (v:=(s:ℤ)-13) ?_ (by omega)
  constructor <;> (try simp only [rayTen]) <;> omega

#print axioms upperTen

end BookExtension.Flags
