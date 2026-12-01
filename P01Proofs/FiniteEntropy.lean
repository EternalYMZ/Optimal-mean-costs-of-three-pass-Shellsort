import P01Proofs.ComparisonWordLower
import Shellsort.NaturalComparisonBounds

/-! Finite-size lower bounds for the realized three-pass counters.
The entropy lower bound charges the stopping comparisons in the three actual passes. -/
noncomputable section
namespace Shellsort.FiniteLower
open HarvestBlockIteration
open scoped BigOperators

theorem comparison_entropy {n h g : ℕ} (hh : 0<h) (hg : 0<g) :
    Real.logb 2 (n.factorial:ℝ) ≤ uniformAverage
      (fun p : RankPlacement n => (threePassComparisonCost p h g hh hg:ℝ)) := by
  let w : PositiveWord := [⟨h,hh⟩,⟨g,hg⟩,⟨1,by decide⟩]
  have bound := ComparisonAudit.word_mean_lower (n:=n) w (by rfl)
  simpa [w,ordinaryWordComparisons,threePassComparisonCost,add_assoc] using bound

theorem shift_entropy {n h g : ℕ} (hn : h<n) (hgh : g<h) (hg : 2≤g) :
    Real.logb 2 (n.factorial:ℝ) + h + g + 1 - 3*n ≤ uniformAverage
      (fun p : RankPlacement n => (threePassInsertionCost p h g (by omega) (by omega):ℝ)) := by
  have point (p : RankPlacement n) :
      (threePassComparisonCost p h g (by omega) (by omega):ℝ) ≤
        (threePassInsertionCost p h g (by omega) (by omega):ℝ) + (3*n-h-g-1:ℕ) := by
    have a := (gapComparisonCost_scan_bounds p h (by omega)).2
    have b := (gapComparisonCost_scan_bounds (gapSort p h) g (by omega)).2
    have c := (gapComparisonCost_scan_bounds (gapSort (gapSort p h) g) 1 (by decide)).2
    exact_mod_cast (show threePassComparisonCost p h g (by omega) (by omega) ≤
        threePassInsertionCost p h g (by omega) (by omega) + (3*n-h-g-1) by
      unfold threePassComparisonCost threePassInsertionCost; omega)
  have av := uniformAverage_mono _ _ point
  rw [uniformAverage_add,uniformAverage_const] at av
  push_cast [Nat.cast_sub (show 1≤3*n-h-g by omega),
    Nat.cast_sub (show g≤3*n-h by omega),Nat.cast_sub (show h≤3*n by omega)] at av
  linarith [comparison_entropy (n:=n) (show 0<h by omega) (show 0<g by omega)]

private theorem log_factorial_from {b k n : ℕ} (hbn : b≤n) (hb : 2^k ≤ b+1) :
    Real.logb 2 (b.factorial:ℝ) + (k:ℝ)*(n-b:ℕ) ≤ Real.logb 2 (n.factorial:ℝ) := by
  induction n, hbn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have pos := Nat.factorial_pos n
    have step : (2:ℝ)^k ≤ n+1 := by exact_mod_cast (show 2^k ≤ n+1 by omega)
    have lg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) step
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one] at lg
    rw [Nat.factorial_succ,Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]
    have a : (n+1-b:ℕ) = n-b+1 := by omega
    rw [a,Nat.cast_add,Nat.cast_one]
    push_cast
    linarith

private theorem floor_log_factorial {n k : ℕ} (h : 2^k ≤ n.factorial) :
    (k:ℝ) ≤ Real.logb 2 (n.factorial:ℝ) := by
  have h' : (2:ℝ)^k ≤ n.factorial := by exact_mod_cast h
  simpa only [Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),mul_one]
    using Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h'

set_option exponentiation.threshold 512 in
/-- The finite lower constant for both genuine counters on the full
short and intermediate length range, with unrestricted legal gaps. -/
theorem finite_lower_moderate {n h g : ℕ} (hn : 16≤n) (bound : n≤9216)
    (hhn : h<n) (hgh : g<h) (hg : 2≤g) :
    let M := uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g (by omega) (by omega):ℝ))
    let C := uniformAverage (fun p : RankPlacement n =>
      (threePassComparisonCost p h g (by omega) (by omega):ℝ))
    (n:ℝ)*Real.sqrt n/64 ≤ M ∧ (n:ℝ)*Real.sqrt n/64 ≤ C := by
  have shifts := shift_entropy hhn hgh hg
  have gaps : (6:ℝ) ≤ (h:ℝ)+g+1 := by exact_mod_cast (show 6≤h+g+1 by omega)
  suffices hshift : (n:ℝ)*Real.sqrt n/64 ≤ uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g (by omega) (by omega):ℝ)) from
    ⟨hshift,hshift.trans (uniform_threePassComparisonCost_bounds n h g (by omega) (by omega)).1⟩
  by_cases lo : n<64
  · have base := floor_log_factorial (n:=16) (k:=44) (by decide)
    have factor := log_factorial_from (k:=4) hn (by decide)
    rw [Nat.cast_sub hn] at factor
    norm_num at base factor
    have nlo : (16:ℝ)≤n := by exact_mod_cast hn
    have nup : (n:ℝ)≤64 := by exact_mod_cast lo.le
    have rt : Real.sqrt n ≤ 8 := (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
    nlinarith only [base,factor,shifts,gaps,nlo,mul_le_mul_of_nonneg_left rt (Nat.cast_nonneg n)]
  · have h64 : 64≤n := by omega
    have base := floor_log_factorial (n:=64) (k:=295) (by decide)
    have factor := log_factorial_from (k:=6) h64 (by decide)
    rw [Nat.cast_sub h64] at factor
    norm_num at base factor
    have nlo : (64:ℝ)≤n := by exact_mod_cast h64
    have nup : (n:ℝ)≤9216 := by exact_mod_cast bound
    have rt : Real.sqrt n ≤ 96 := (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)
    nlinarith only [base,factor,shifts,gaps,nlo,mul_le_mul_of_nonneg_left rt (Nat.cast_nonneg n)]

end Shellsort.FiniteLower
end
