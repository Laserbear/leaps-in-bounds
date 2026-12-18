import MiddleFaces
import Mathlib.Tactic.IntervalCases
import Mid22_0
import Mid22_1
import Mid22_2
import Mid22_3
import Mid23_0
import Mid23_1
import Mid24_0
import Mid25_0
import Mid26_0
import Mid27_0
import Mid27_1
import Mid27_2
import Mid28_0
import Mid29_0
import Mid30_0
import Mid31_0
import Mid32_0
import Mid33_0
import Mid34_0
import Mid35_0
import Mid36_0
import Mid37_0
import Mid38_0
import Mid39_0
import Mid40_0
import Mid41_0
import Mid42_0
import Mid43_0
import Mid44_0
import Mid45_0
import Mid46_0

/-! The 31 sheets cover all even total degrees for 22 ≤ s ≤ 46. -/
namespace BookAudit.Middle
open Finset
open LeapsInBounds.BookRamsey
open LeapsInBounds.Proofs.BookRamseyWeighted

theorem no47 (A : Cubic.Mat 47) (h : Avoiding 2 21 A) : False := by
  have hd (i : Fin 47) : deg A i ≤ 27 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  obtain ⟨z,hz⟩ := even_mass h
  by_cases cut0 : mass A ≤ 714
  · exact exclude sheet22_0 valid22_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low cut0
  by_cases cut1 : mass A ≤ 718
  · exact exclude sheet22_1 valid22_1 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (716:ℤ) ≤ mass A by omega) cut1
  by_cases cut2 : mass A ≤ 854
  · exact exclude sheet22_2 valid22_2 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (720:ℤ) ≤ mass A by omega) cut2
  exact exclude sheet22_3 valid22_3 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (856:ℤ) ≤ mass A by omega) high

theorem upper22 : UpperBound 3 22 47 :=
  upperBound_of_no_avoiding (r := 2) (b := 21) (by decide) (by decide) no47

theorem no49 (A : Cubic.Mat 49) (h : Avoiding 2 22 A) : False := by
  have hd (i : Fin 49) : deg A i ≤ 28 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  obtain ⟨z,hz⟩ := even_mass h
  by_cases cut0 : mass A ≤ 786
  · exact exclude sheet23_0 valid23_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low cut0
  exact exclude sheet23_1 valid23_1 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (788:ℤ) ≤ mass A by omega) high

theorem upper23 : UpperBound 3 23 49 :=
  upperBound_of_no_avoiding (r := 2) (b := 22) (by decide) (by decide) no49

theorem no51 (A : Cubic.Mat 51) (h : Avoiding 2 23 A) : False := by
  have hd (i : Fin 51) : deg A i ≤ 29 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet24_0 valid24_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper24 : UpperBound 3 24 51 :=
  upperBound_of_no_avoiding (r := 2) (b := 23) (by decide) (by decide) no51

theorem no53 (A : Cubic.Mat 53) (h : Avoiding 2 24 A) : False := by
  have hd (i : Fin 53) : deg A i ≤ 30 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet25_0 valid25_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper25 : UpperBound 3 25 53 :=
  upperBound_of_no_avoiding (r := 2) (b := 24) (by decide) (by decide) no53

theorem no55 (A : Cubic.Mat 55) (h : Avoiding 2 25 A) : False := by
  have hd (i : Fin 55) : deg A i ≤ 31 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet26_0 valid26_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper26 : UpperBound 3 26 55 :=
  upperBound_of_no_avoiding (r := 2) (b := 25) (by decide) (by decide) no55

theorem no57 (A : Cubic.Mat 57) (h : Avoiding 2 26 A) : False := by
  have hd (i : Fin 57) : deg A i ≤ 32 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  obtain ⟨z,hz⟩ := even_mass h
  by_cases cut0 : mass A ≤ 1048
  · exact exclude sheet27_0 valid27_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low cut0
  by_cases cut1 : mass A ≤ 1058
  · exact exclude sheet27_1 valid27_1 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (1050:ℤ) ≤ mass A by omega) cut1
  exact exclude sheet27_2 valid27_2 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) (show (1060:ℤ) ≤ mass A by omega) high

theorem upper27 : UpperBound 3 27 57 :=
  upperBound_of_no_avoiding (r := 2) (b := 26) (by decide) (by decide) no57

theorem no59 (A : Cubic.Mat 59) (h : Avoiding 2 27 A) : False := by
  have hd (i : Fin 59) : deg A i ≤ 33 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet28_0 valid28_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper28 : UpperBound 3 28 59 :=
  upperBound_of_no_avoiding (r := 2) (b := 27) (by decide) (by decide) no59

theorem no61 (A : Cubic.Mat 61) (h : Avoiding 2 28 A) : False := by
  have hd (i : Fin 61) : deg A i ≤ 34 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet29_0 valid29_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper29 : UpperBound 3 29 61 :=
  upperBound_of_no_avoiding (r := 2) (b := 28) (by decide) (by decide) no61

theorem no63 (A : Cubic.Mat 63) (h : Avoiding 2 29 A) : False := by
  have hd (i : Fin 63) : deg A i ≤ 35 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet30_0 valid30_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper30 : UpperBound 3 30 63 :=
  upperBound_of_no_avoiding (r := 2) (b := 29) (by decide) (by decide) no63

theorem no65 (A : Cubic.Mat 65) (h : Avoiding 2 30 A) : False := by
  have hd (i : Fin 65) : deg A i ≤ 36 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet31_0 valid31_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper31 : UpperBound 3 31 65 :=
  upperBound_of_no_avoiding (r := 2) (b := 30) (by decide) (by decide) no65

theorem no67 (A : Cubic.Mat 67) (h : Avoiding 2 31 A) : False := by
  have hd (i : Fin 67) : deg A i ≤ 37 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet32_0 valid32_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper32 : UpperBound 3 32 67 :=
  upperBound_of_no_avoiding (r := 2) (b := 31) (by decide) (by decide) no67

theorem no69 (A : Cubic.Mat 69) (h : Avoiding 2 32 A) : False := by
  have hd (i : Fin 69) : deg A i ≤ 38 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet33_0 valid33_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper33 : UpperBound 3 33 69 :=
  upperBound_of_no_avoiding (r := 2) (b := 32) (by decide) (by decide) no69

theorem no71 (A : Cubic.Mat 71) (h : Avoiding 2 33 A) : False := by
  have hd (i : Fin 71) : deg A i ≤ 39 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet34_0 valid34_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper34 : UpperBound 3 34 71 :=
  upperBound_of_no_avoiding (r := 2) (b := 33) (by decide) (by decide) no71

theorem no73 (A : Cubic.Mat 73) (h : Avoiding 2 34 A) : False := by
  have hd (i : Fin 73) : deg A i ≤ 40 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet35_0 valid35_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper35 : UpperBound 3 35 73 :=
  upperBound_of_no_avoiding (r := 2) (b := 34) (by decide) (by decide) no73

theorem no75 (A : Cubic.Mat 75) (h : Avoiding 2 35 A) : False := by
  have hd (i : Fin 75) : deg A i ≤ 41 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet36_0 valid36_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper36 : UpperBound 3 36 75 :=
  upperBound_of_no_avoiding (r := 2) (b := 35) (by decide) (by decide) no75

theorem no77 (A : Cubic.Mat 77) (h : Avoiding 2 36 A) : False := by
  have hd (i : Fin 77) : deg A i ≤ 42 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet37_0 valid37_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper37 : UpperBound 3 37 77 :=
  upperBound_of_no_avoiding (r := 2) (b := 36) (by decide) (by decide) no77

theorem no79 (A : Cubic.Mat 79) (h : Avoiding 2 37 A) : False := by
  have hd (i : Fin 79) : deg A i ≤ 43 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet38_0 valid38_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper38 : UpperBound 3 38 79 :=
  upperBound_of_no_avoiding (r := 2) (b := 37) (by decide) (by decide) no79

theorem no81 (A : Cubic.Mat 81) (h : Avoiding 2 38 A) : False := by
  have hd (i : Fin 81) : deg A i ≤ 44 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet39_0 valid39_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper39 : UpperBound 3 39 81 :=
  upperBound_of_no_avoiding (r := 2) (b := 38) (by decide) (by decide) no81

theorem no83 (A : Cubic.Mat 83) (h : Avoiding 2 39 A) : False := by
  have hd (i : Fin 83) : deg A i ≤ 45 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet40_0 valid40_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper40 : UpperBound 3 40 83 :=
  upperBound_of_no_avoiding (r := 2) (b := 39) (by decide) (by decide) no83

theorem no85 (A : Cubic.Mat 85) (h : Avoiding 2 40 A) : False := by
  have hd (i : Fin 85) : deg A i ≤ 46 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet41_0 valid41_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper41 : UpperBound 3 41 85 :=
  upperBound_of_no_avoiding (r := 2) (b := 40) (by decide) (by decide) no85

theorem no87 (A : Cubic.Mat 87) (h : Avoiding 2 41 A) : False := by
  have hd (i : Fin 87) : deg A i ≤ 47 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet42_0 valid42_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper42 : UpperBound 3 42 87 :=
  upperBound_of_no_avoiding (r := 2) (b := 41) (by decide) (by decide) no87

theorem no89 (A : Cubic.Mat 89) (h : Avoiding 2 42 A) : False := by
  have hd (i : Fin 89) : deg A i ≤ 48 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet43_0 valid43_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper43 : UpperBound 3 43 89 :=
  upperBound_of_no_avoiding (r := 2) (b := 42) (by decide) (by decide) no89

theorem no91 (A : Cubic.Mat 91) (h : Avoiding 2 43 A) : False := by
  have hd (i : Fin 91) : deg A i ≤ 49 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet44_0 valid44_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper44 : UpperBound 3 44 91 :=
  upperBound_of_no_avoiding (r := 2) (b := 43) (by decide) (by decide) no91

theorem no93 (A : Cubic.Mat 93) (h : Avoiding 2 44 A) : False := by
  have hd (i : Fin 93) : deg A i ≤ 50 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet45_0 valid45_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper45 : UpperBound 3 45 93 :=
  upperBound_of_no_avoiding (r := 2) (b := 44) (by decide) (by decide) no93

theorem no95 (A : Cubic.Mat 95) (h : Avoiding 2 45 A) : False := by
  have hd (i : Fin 95) : deg A i ≤ 51 := Series.max_degree h (by decide) i
  have low : 0 ≤ mass A := sum_nonneg fun i _ => deg_nonneg h i
  have high := sum_le_sum (s:=univ) fun i _ => hd i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at high
  exact exclude sheet46_0 valid46_0 h (fun i => ⟨deg_nonneg h i,hd i⟩) rfl
      (by decide) low high

theorem upper46 : UpperBound 3 46 95 :=
  upperBound_of_no_avoiding (r := 2) (b := 45) (by decide) (by decide) no95

theorem upper (s : ℕ) (low : 22 ≤ s) (high : s ≤ 46) :
    UpperBound 3 s (2*s+3) := by
  interval_cases s
  · exact upper22
  · exact upper23
  · exact upper24
  · exact upper25
  · exact upper26
  · exact upper27
  · exact upper28
  · exact upper29
  · exact upper30
  · exact upper31
  · exact upper32
  · exact upper33
  · exact upper34
  · exact upper35
  · exact upper36
  · exact upper37
  · exact upper38
  · exact upper39
  · exact upper40
  · exact upper41
  · exact upper42
  · exact upper43
  · exact upper44
  · exact upper45
  · exact upper46

#print axioms upper

end BookAudit.Middle
