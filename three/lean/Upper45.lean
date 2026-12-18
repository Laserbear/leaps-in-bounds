import Faces45
import Family45Table0
import Family45Table1
import FamilyLower

/-! The final case at order 45. The two sheets cover all even degree sums. -/
namespace BookAudit.At45
open Finset
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem no45 (A : Mat) (h : Avoiding 2 20 A) : False := by
  obtain ⟨z,hz⟩ := Middle.even_mass h
  have hd (i : V) : deg A i ≤ 26 := Series.max_degree h (by decide) i
  have low : 0 ≤ Middle.mass A := sum_nonneg fun i _ => deg_nonneg h i
  by_cases cut : Middle.mass A ≤ 664
  · exact exclude sheet0 valid0 h (fun i => ⟨deg_nonneg h i,hd i⟩) low cut
  · have hi := sum_le_sum (s:=univ) fun i _ => hd i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hi
    exact exclude sheet1 valid1 h (fun i => ⟨deg_nonneg h i,hd i⟩)
      (show (666:ℤ) ≤ Middle.mass A by omega) hi

theorem upper21 : UpperBound 3 21 45 :=
  upperBound_of_no_avoiding (r := 2) (b := 20) (by decide) (by decide) no45

theorem exact21 : LowerBound 3 21 45 ∧ UpperBound 3 21 45 :=
  ⟨familyLower 21,upper21⟩

#print axioms exact21

end BookAudit.At45
