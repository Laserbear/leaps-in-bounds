import BookExtension.Lower
import BookExtension.QuadraticUniformLeft0
import BookExtension.QuadraticUniformLeft1
import BookExtension.QuadraticUniformLeft2
import BookExtension.QuadraticUniformLeft3
import BookExtension.QuadraticUniformLeft4
import BookExtension.QuadraticUniformRight0
import BookExtension.QuadraticUniformRight1
import BookExtension.QuadraticUniformRight2
import BookExtension.QuadraticUniformRight3
import BookExtension.QuadraticUniformRight4
import BookExtension.QuadraticUniformLoc0
import BookExtension.QuadraticUniformLoc1
import BookExtension.QuadraticUniformLoc2
import BookExtension.QuadraticUniformLoc3
import BookExtension.QuadraticUniformProd0
import BookExtension.QuadraticUniformProd2
import BookExtension.QuadraticUniformProd3
import BookExtension.QuadraticUniformProd4
import BookExtension.QuadraticUniformProd6
import BookExtension.QuadraticUniformProd7
import BookExtension.QuadraticUniformProd9
import BookExtension.QuadraticUniformProd10
import BookExtension.QuadraticUniformPair0
import BookExtension.QuadraticUniformPair1

namespace BookExtension.Flags
open LeapsInBounds.Proofs.BookRamseyWeighted
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

open LeapsInBounds.BookRamsey

theorem excludeUniform {N : ℕ} {r b u v : ℤ} {A : Mat N} (h : Avoiding r b A)
    (q : Along rayUniform N r b u v) (hn : 6 ≤ N) : False := by
  have all : ValidPoly (freq A 6 S5_6) u v (qjoin (qjoin (qjoin (qjoin partUniformLeft0 (qjoin partUniformLeft1 partUniformLeft2)) (qjoin partUniformLeft3 (qjoin partUniformLeft4 partUniformRight0))) (qjoin (qjoin partUniformRight1 (qjoin partUniformRight2 partUniformRight3)) (qjoin partUniformRight4 (qjoin partUniformLoc0 partUniformLoc1)))) (qjoin (qjoin (qjoin partUniformLoc2 (qjoin partUniformLoc3 partUniformProd0)) (qjoin partUniformProd2 (qjoin partUniformProd3 partUniformProd4))) (qjoin (qjoin partUniformProd6 (qjoin partUniformProd7 partUniformProd9)) (qjoin partUniformProd10 (qjoin partUniformPair0 partUniformPair1))))) :=
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidUniformLeft0 h q)
    (ValidPoly.add (paidUniformLeft1 h q (by omega))
    (paidUniformLeft2 h q (by omega))))
    (ValidPoly.add (paidUniformLeft3 h q (by omega))
    (ValidPoly.add (paidUniformLeft4 h q (by omega))
    (paidUniformRight0 h q))))
    (ValidPoly.add (ValidPoly.add (paidUniformRight1 h q (by omega))
    (ValidPoly.add (paidUniformRight2 h q (by omega))
    (paidUniformRight3 h q (by omega))))
    (ValidPoly.add (paidUniformRight4 h q (by omega))
    (ValidPoly.add (paidUniformLoc0 h q hn)
    (paidUniformLoc1 h q hn)))))
    (ValidPoly.add (ValidPoly.add (ValidPoly.add (paidUniformLoc2 h q hn)
    (ValidPoly.add (paidUniformLoc3 h q hn)
    (paidUniformProd0 h q hn)))
    (ValidPoly.add (paidUniformProd2 h q hn)
    (ValidPoly.add (paidUniformProd3 h q hn)
    (paidUniformProd4 h q hn))))
    (ValidPoly.add (ValidPoly.add (paidUniformProd6 h q hn)
    (ValidPoly.add (paidUniformProd7 h q hn)
    (paidUniformProd9 h q hn)))
    (ValidPoly.add (paidUniformProd10 h q hn)
    (ValidPoly.add (paidUniformPair0 h q hn)
    (paidUniformPair1 h q hn))))))
  obtain ⟨i,hi,hp⟩ := witnessed5_6 h hn
  apply ValidPoly.impossible (d:=S5_6.length) all q.pos q.nn (freq_nn A _ _)
    (by simp [freq]) (by decide)
  · exact ⟨i,hi,by simpa [freq] using hp⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem upperUniform (m s : ℕ) (hs : 10 ≤ s) (bound : 10 * m + 10 ≤ 1 * s + 10) :
    UpperBound m s (2*s+3) := by
  apply upperBound_of_no_avoiding (r:=((m:ℤ)-1)) (b:=(s:ℤ)-1) (by omega) (by omega)
  intro A h
  refine excludeUniform h (u:=10) (v:=(s:ℤ)-10) ?_ (by omega)
  constructor <;> (try simp only [rayUniform]) <;> omega

#print axioms upperUniform

end BookExtension.Flags
