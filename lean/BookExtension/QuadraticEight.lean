import BookExtension.Lower
import BookExtension.QuadraticEightLeft0
import BookExtension.QuadraticEightLeft1
import BookExtension.QuadraticEightLeft2
import BookExtension.QuadraticEightLeft3
import BookExtension.QuadraticEightLeft4
import BookExtension.QuadraticEightRight0
import BookExtension.QuadraticEightRight1
import BookExtension.QuadraticEightRight2
import BookExtension.QuadraticEightRight3
import BookExtension.QuadraticEightRight4
import BookExtension.QuadraticEightLoc0
import BookExtension.QuadraticEightLoc1
import BookExtension.QuadraticEightLoc2
import BookExtension.QuadraticEightLoc3
import BookExtension.QuadraticEightProd2
import BookExtension.QuadraticEightProd4
import BookExtension.QuadraticEightProd6
import BookExtension.QuadraticEightProd7
import BookExtension.QuadraticEightProd8
import BookExtension.QuadraticEightProd9
import BookExtension.QuadraticEightProd10
import BookExtension.QuadraticEightPair0
import BookExtension.QuadraticEightPair1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeEight {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayEight N r b u v) (hn : 6 ≤ N) : False := by
  have all : ValidPoly (freq A 6 S5_6) u v (qjoin (qjoin (qjoin (qjoin partEightLeft0 partEightLeft1) (qjoin partEightLeft2 (qjoin partEightLeft3 partEightLeft4))) (qjoin (qjoin partEightRight0 (qjoin partEightRight1 partEightRight2)) (qjoin partEightRight3 (qjoin partEightRight4 partEightLoc0)))) (qjoin (qjoin (qjoin partEightLoc1 (qjoin partEightLoc2 partEightLoc3)) (qjoin partEightProd2 (qjoin partEightProd4 partEightProd6))) (qjoin (qjoin partEightProd7 (qjoin partEightProd8 partEightProd9)) (qjoin partEightProd10 (qjoin partEightPair0 partEightPair1))))) :=
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidEightLeft0 h q)
    (paidEightLeft1 h q (by omega)))
    (ValidPoly.add (paidEightLeft2 h q (by omega))
    (ValidPoly.add (paidEightLeft3 h q (by omega))
    (paidEightLeft4 h q (by omega)))))
    (ValidPoly.add (ValidPoly.add (paidEightRight0 h q)
    (ValidPoly.add (paidEightRight1 h q (by omega))
    (paidEightRight2 h q (by omega))))
    (ValidPoly.add (paidEightRight3 h q (by omega))
    (ValidPoly.add (paidEightRight4 h q (by omega))
    (paidEightLoc0 h q hn)))))
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidEightLoc1 h q hn)
    (ValidPoly.add (paidEightLoc2 h q hn)
    (paidEightLoc3 h q hn)))
    (ValidPoly.add (paidEightProd2 h q hn)
    (ValidPoly.add (paidEightProd4 h q hn)
    (paidEightProd6 h q hn))))
    (ValidPoly.add (ValidPoly.add (paidEightProd7 h q hn)
    (ValidPoly.add (paidEightProd8 h q hn)
    (paidEightProd9 h q hn)))
    (ValidPoly.add (paidEightProd10 h q hn)
    (ValidPoly.add (paidEightPair0 h q hn)
    (paidEightPair1 h q hn))))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply ValidPoly.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upperEight (m s : ℕ) (hs : 42 ≤ s) (bound : 8 * m + 42 ≤ 1 * s + 8) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeEight h (u:=8) (v:=(s:ℤ)-42) ?_ (by omega)
  constructor <;> (try simp only [rayEight]) <;> omega

#print axioms upperEight

end BookExtension.Flags
