import P01Details.SecondRoundingPhysical
import P01Details.SecondReflection

noncomputable section
namespace Shellsort.F09Second
open Finset

/-- Sum of the integrated pairwise absolute binomial differences, with the original pivot
excluded and the lengths of long and short chains retained. -/
def paperSecondDistance (n h : ℕ) (i : Fin n) :=
  let o := i.val%h
  let L s := sourceTrialLength (n/h) (n%h) s
  ∑ s : Fin h, if s.val=o then 0 else
    ∫ t : ℝ in 0..1, countDifference (L o-1) (L s.val) t

private theorem second_positive_distance (n h : ℕ) (hh : 0<h) (i : Fin n) :
    |(∫ t : ℝ in 0..1, positiveTag n h i t) - paperSecondDistance n h i/2|≤((h:ℝ)-1)/2 := by
  let o : Fin h := ⟨i.val%h,Nat.mod_lt _ hh⟩
  let L (s : Fin h) := sourceTrialLength (n/h) (n%h) s.val
  let δ (s : Fin h) := if s.val<o.val then 1 else 0
  let A (s : Fin h) (t : ℝ) := if s=o then 0 else positivePair (L o-1) (L s) (δ s) t
  let B (s : Fin h) := if s=o then 0 else ∫ t : ℝ in 0..1, countDifference (L o-1) (L s) t
  have length_pos : 0<L o := lt_of_le_of_lt (Nat.zero_le _) (positionChainEquiv n h hh i).2.isLt
  have args (s : Fin h) : δ s≤1 ∧ (L o-1)+δ s≤L s ∧ L s≤(L o-1)+δ s+1 := by
    dsimp only [L,δ,sourceTrialLength] at *
    split_ifs at * <;> omega
  have each (s : Fin h) : |(∫ t : ℝ in 0..1, A s t) - B s/2| ≤ if s=o then 0 else 1/2 := by
    by_cases eqv : s=o
    · simp [A,B,eqv]
    · simpa [A,B,eqv,positivePair] using integrated_positive_reflection (L o-1) (L s) (δ s)
        (args s).1 (args s).2.1 (args s).2.2
  have tag : positiveTag n h i = fun t => ∑ s, A s t := by
    funext t; unfold positiveTag
    apply sum_congr rfl
    intro s _
    simp only [A,o,L,δ,Fin.ext_iff]
  have tar : paperSecondDistance n h i = ∑ s, B s := by
    unfold paperSecondDistance
    apply sum_congr rfl
    intro s _
    simp only [B,o,L,Fin.ext_iff]
  have j (s : Fin h) (_ : s∈univ) : IntervalIntegrable (A s) MeasureTheory.volume 0 1 := by
    unfold A
    by_cases same : s=o
    · simp [same]
    · simp only [same,ite_false]
      exact (positivePair_continuous ..).intervalIntegrable ..
  have mass : (∑ s : Fin h, if s=o then (0:ℝ) else 1/2) = ((h:ℝ)-1)/2 := by
    have item (s : Fin h) : (if s=o then (0:ℝ) else 1/2) = 1/2-(if s=o then 1/2 else 0) := by
      split_ifs <;> ring
    simp_rw [item,sum_sub_distrib]
    simp; ring
  rw [tag,tar,intervalIntegral.integral_finsetSum j,Finset.sum_div,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← mass]
  exact sum_le_sum fun s _ => each s

/-- Exact finite remainder in the paper's second-pass rounding estimate, for the
uniform mean of the executed second insertion pass on the true first-pass output. -/
theorem paper_second_rounding (n h g : ℕ) (hh : 0<h) (hg : 0<g) (cop : h.Coprime g) :
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ))
        - (∑ i : Fin n, paperSecondDistance n h i)/(2*g)| ≤
      (n:ℝ)/2*(3*((g:ℝ)-1)+((h:ℝ)-1)/g) := by
  let C := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ))
  let P := ∑ i : Fin n, ∫ t : ℝ in 0..1, positiveTag n h i t
  let D := ∑ i : Fin n, paperSecondDistance n h i
  have ph : |(g:ℝ)*C-P|≤n*((g:ℝ)-1) := paper_second_positive_integral n h g hh hg cop
  have gap : |P-D/2|≤n*(((h:ℝ)-1)/2) := by
    simp only [P,D,Finset.sum_div,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun i _ => second_positive_distance n h hh i)
  have tri := (abs_sub_le ((g:ℝ)*C) P (D/2)).trans (add_le_add ph gap)
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have g1 : (1:ℝ)≤g := by exact_mod_cast hg
  have unit : (g:ℝ)-1≤3/2*g*((g:ℝ)-1) := by nlinarith only [sq_nonneg ((g:ℝ)-1),g1]
  have mulunit := mul_le_mul_of_nonneg_left unit (show 0≤(n:ℝ) by positivity)
  change |C-D/(2*g)|≤_
  rw [show C-D/(2*g)=((g:ℝ)*C-D/2)/g by field_simp,abs_div,abs_of_pos gp,div_le_iff₀ gp]
  field_simp at tri ⊢
  nlinarith only [tri,mulunit]

end Shellsort.F09Second
