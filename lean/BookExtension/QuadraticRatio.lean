import BookExtension.Lower
import BookExtension.QuadraticRatioLeft0
import BookExtension.QuadraticRatioLeft1
import BookExtension.QuadraticRatioLeft2
import BookExtension.QuadraticRatioLeft3
import BookExtension.QuadraticRatioLeft4
import BookExtension.QuadraticRatioRight0
import BookExtension.QuadraticRatioRight1
import BookExtension.QuadraticRatioRight2
import BookExtension.QuadraticRatioRight3
import BookExtension.QuadraticRatioRight4
import BookExtension.QuadraticRatioLoc0
import BookExtension.QuadraticRatioLoc1
import BookExtension.QuadraticRatioLoc2
import BookExtension.QuadraticRatioLoc3
import BookExtension.QuadraticRatioProd0
import BookExtension.QuadraticRatioProd2
import BookExtension.QuadraticRatioProd4
import BookExtension.QuadraticRatioProd6
import BookExtension.QuadraticRatioProd7
import BookExtension.QuadraticRatioProd8
import BookExtension.QuadraticRatioProd9
import BookExtension.QuadraticRatioProd10
import BookExtension.QuadraticRatioPair0
import BookExtension.QuadraticRatioPair1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeRatio {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayRatio N r b u v) (hn : 6 ≤ N) : False := by
  have all : ValidPoly (freq A 6 S5_6) u v (qjoin (qjoin (qjoin (qjoin partRatioLeft0 (qjoin partRatioLeft1 partRatioLeft2)) (qjoin partRatioLeft3 (qjoin partRatioLeft4 partRatioRight0))) (qjoin (qjoin partRatioRight1 (qjoin partRatioRight2 partRatioRight3)) (qjoin partRatioRight4 (qjoin partRatioLoc0 partRatioLoc1)))) (qjoin (qjoin (qjoin partRatioLoc2 (qjoin partRatioLoc3 partRatioProd0)) (qjoin partRatioProd2 (qjoin partRatioProd4 partRatioProd6))) (qjoin (qjoin partRatioProd7 (qjoin partRatioProd8 partRatioProd9)) (qjoin partRatioProd10 (qjoin partRatioPair0 partRatioPair1))))) :=
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidRatioLeft0 h q)
    (ValidPoly.add (paidRatioLeft1 h q (by omega))
    (paidRatioLeft2 h q (by omega))))
    (ValidPoly.add (paidRatioLeft3 h q (by omega))
    (ValidPoly.add (paidRatioLeft4 h q (by omega))
    (paidRatioRight0 h q))))
    (ValidPoly.add (ValidPoly.add (paidRatioRight1 h q (by omega))
    (ValidPoly.add (paidRatioRight2 h q (by omega))
    (paidRatioRight3 h q (by omega))))
    (ValidPoly.add (paidRatioRight4 h q (by omega))
    (ValidPoly.add (paidRatioLoc0 h q hn)
    (paidRatioLoc1 h q hn)))))
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidRatioLoc2 h q hn)
    (ValidPoly.add (paidRatioLoc3 h q hn)
    (paidRatioProd0 h q hn)))
    (ValidPoly.add (paidRatioProd2 h q hn)
    (ValidPoly.add (paidRatioProd4 h q hn)
    (paidRatioProd6 h q hn))))
    (ValidPoly.add (ValidPoly.add (paidRatioProd7 h q hn)
    (ValidPoly.add (paidRatioProd8 h q hn)
    (paidRatioProd9 h q hn)))
    (ValidPoly.add (paidRatioProd10 h q hn)
    (ValidPoly.add (paidRatioPair0 h q hn)
    (paidRatioPair1 h q hn))))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply ValidPoly.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upperRatio (m s : ℕ) (hs : 62 ≤ s) (bound : 71 * m + 558 ≤ 9 * s + 71) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeRatio h (u:=71) (v:=(s:ℤ)-62) ?_ (by omega)
  constructor <;> (try simp only [rayRatio]) <;> omega

#print axioms upperRatio

end BookExtension.Flags
