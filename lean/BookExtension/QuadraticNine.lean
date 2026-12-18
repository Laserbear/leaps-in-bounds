import BookExtension.Lower
import BookExtension.QuadraticNineLeft0
import BookExtension.QuadraticNineLeft1
import BookExtension.QuadraticNineLeft2
import BookExtension.QuadraticNineLeft3
import BookExtension.QuadraticNineLeft4
import BookExtension.QuadraticNineRight0
import BookExtension.QuadraticNineRight1
import BookExtension.QuadraticNineRight2
import BookExtension.QuadraticNineRight3
import BookExtension.QuadraticNineRight4
import BookExtension.QuadraticNineLoc0
import BookExtension.QuadraticNineLoc1
import BookExtension.QuadraticNineLoc2
import BookExtension.QuadraticNineLoc3
import BookExtension.QuadraticNineProd0
import BookExtension.QuadraticNineProd2
import BookExtension.QuadraticNineProd3
import BookExtension.QuadraticNineProd5
import BookExtension.QuadraticNineProd6
import BookExtension.QuadraticNineProd7
import BookExtension.QuadraticNineProd9
import BookExtension.QuadraticNineProd10
import BookExtension.QuadraticNinePair0
import BookExtension.QuadraticNinePair1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeNine {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayNine N r b u v) (hn : 6 ≤ N) : False := by
  have all : ValidPoly (freq A 6 S5_6) u v (qjoin (qjoin (qjoin (qjoin partNineLeft0 (qjoin partNineLeft1 partNineLeft2)) (qjoin partNineLeft3 (qjoin partNineLeft4 partNineRight0))) (qjoin (qjoin partNineRight1 (qjoin partNineRight2 partNineRight3)) (qjoin partNineRight4 (qjoin partNineLoc0 partNineLoc1)))) (qjoin (qjoin (qjoin partNineLoc2 (qjoin partNineLoc3 partNineProd0)) (qjoin partNineProd2 (qjoin partNineProd3 partNineProd5))) (qjoin (qjoin partNineProd6 (qjoin partNineProd7 partNineProd9)) (qjoin partNineProd10 (qjoin partNinePair0 partNinePair1))))) :=
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidNineLeft0 h q)
    (ValidPoly.add (paidNineLeft1 h q (by omega))
    (paidNineLeft2 h q (by omega))))
    (ValidPoly.add (paidNineLeft3 h q (by omega))
    (ValidPoly.add (paidNineLeft4 h q (by omega))
    (paidNineRight0 h q))))
    (ValidPoly.add (ValidPoly.add (paidNineRight1 h q (by omega))
    (ValidPoly.add (paidNineRight2 h q (by omega))
    (paidNineRight3 h q (by omega))))
    (ValidPoly.add (paidNineRight4 h q (by omega))
    (ValidPoly.add (paidNineLoc0 h q hn)
    (paidNineLoc1 h q hn)))))
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidNineLoc2 h q hn)
    (ValidPoly.add (paidNineLoc3 h q hn)
    (paidNineProd0 h q hn)))
    (ValidPoly.add (paidNineProd2 h q hn)
    (ValidPoly.add (paidNineProd3 h q hn)
    (paidNineProd5 h q hn))))
    (ValidPoly.add (ValidPoly.add (paidNineProd6 h q hn)
    (ValidPoly.add (paidNineProd7 h q hn)
    (paidNineProd9 h q hn)))
    (ValidPoly.add (paidNineProd10 h q hn)
    (ValidPoly.add (paidNinePair0 h q hn)
    (paidNinePair1 h q hn))))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply ValidPoly.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upperNine (m s : ℕ) (hs : 17 ≤ s) (bound : 9 * m + 17 ≤ 1 * s + 9) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeNine h (u:=9) (v:=(s:ℤ)-17) ?_ (by omega)
  constructor <;> (try simp only [rayNine]) <;> omega

#print axioms upperNine

end BookExtension.Flags
