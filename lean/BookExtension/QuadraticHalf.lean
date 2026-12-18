import BookExtension.Lower
import BookExtension.QuadraticHalfLeft0
import BookExtension.QuadraticHalfLeft1
import BookExtension.QuadraticHalfLeft2
import BookExtension.QuadraticHalfLeft3
import BookExtension.QuadraticHalfLeft4
import BookExtension.QuadraticHalfRight0
import BookExtension.QuadraticHalfRight1
import BookExtension.QuadraticHalfRight2
import BookExtension.QuadraticHalfRight3
import BookExtension.QuadraticHalfRight4
import BookExtension.QuadraticHalfLoc0
import BookExtension.QuadraticHalfLoc1
import BookExtension.QuadraticHalfLoc2
import BookExtension.QuadraticHalfLoc3
import BookExtension.QuadraticHalfProd4
import BookExtension.QuadraticHalfProd6
import BookExtension.QuadraticHalfProd7
import BookExtension.QuadraticHalfProd9
import BookExtension.QuadraticHalfPair0
import BookExtension.QuadraticHalfPair1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeHalf {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayHalf N r b u v) (hn : 6 ≤ N) : False := by
  have all : ValidPoly (freq A 6 S5_6) u v (qjoin (qjoin (qjoin (qjoin partHalfLeft0 partHalfLeft1) (qjoin partHalfLeft2 (qjoin partHalfLeft3 partHalfLeft4))) (qjoin (qjoin partHalfRight0 partHalfRight1) (qjoin partHalfRight2 (qjoin partHalfRight3 partHalfRight4)))) (qjoin (qjoin (qjoin partHalfLoc0 partHalfLoc1) (qjoin partHalfLoc2 (qjoin partHalfLoc3 partHalfProd4))) (qjoin (qjoin partHalfProd6 partHalfProd7) (qjoin partHalfProd9 (qjoin partHalfPair0 partHalfPair1))))) :=
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidHalfLeft0 h q)
    (paidHalfLeft1 h q (by omega)))
    (ValidPoly.add (paidHalfLeft2 h q (by omega))
    (ValidPoly.add (paidHalfLeft3 h q (by omega))
    (paidHalfLeft4 h q (by omega)))))
    (ValidPoly.add (ValidPoly.add (paidHalfRight0 h q)
    (paidHalfRight1 h q (by omega)))
    (ValidPoly.add (paidHalfRight2 h q (by omega))
    (ValidPoly.add (paidHalfRight3 h q (by omega))
    (paidHalfRight4 h q (by omega))))))
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidHalfLoc0 h q hn)
    (paidHalfLoc1 h q hn))
    (ValidPoly.add (paidHalfLoc2 h q hn)
    (ValidPoly.add (paidHalfLoc3 h q hn)
    (paidHalfProd4 h q hn))))
    (ValidPoly.add (ValidPoly.add (paidHalfProd6 h q hn)
    (paidHalfProd7 h q hn))
    (ValidPoly.add (paidHalfProd9 h q hn)
    (ValidPoly.add (paidHalfPair0 h q hn)
    (paidHalfPair1 h q hn))))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply ValidPoly.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upperHalf (m s : ℕ) (hs : 22 ≤ s) (bound : 17 * m + 44 ≤ 2 * s + 17) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeHalf h (u:=17) (v:=(s:ℤ)-22) ?_ (by omega)
  constructor <;> (try simp only [rayHalf]) <;> omega

#print axioms upperHalf

end BookExtension.Flags
