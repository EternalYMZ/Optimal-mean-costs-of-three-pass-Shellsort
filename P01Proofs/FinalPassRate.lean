import P01Proofs.FinalPassBound
import P01Proofs.WallisError
import Shellsort.GapComparisonBridge

noncomputable section
namespace Shellsort.F09.FourPass
open Shellsort.F09Second Filter
open scoped Topology

def finalCoefficient (d : ℕ) : ℝ := (Real.sqrt Real.pi/8)*((d:ℝ)-1)/Real.sqrt d

private theorem floor_sqrt {n h : ℕ} (hh : 0<h) :
    Real.sqrt (n/h : ℕ) ≤ Real.sqrt n / Real.sqrt h ∧
    Real.sqrt n / Real.sqrt h ≤ Real.sqrt (n/h : ℕ)+1 := by
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  have decomp : (n%h:ℕ)+(h:ℝ)*(n/h:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n h
  have rem : (n%h:ℕ) < (h:ℝ) := by exact_mod_cast Nat.mod_lt n hh
  have lower : ((n/h:ℕ):ℝ) ≤ n/h := (le_div_iff₀ hr).mpr (by nlinarith only [decomp, Nat.cast_nonneg (α:=ℝ) (n%h)])
  have upper : (n:ℝ)/h ≤ (n/h:ℕ)+1 := (div_le_iff₀ hr).mpr (by linarith only [decomp,rem])
  rw [← Real.sqrt_div (Nat.cast_nonneg n)]
  refine ⟨Real.sqrt_le_sqrt lower, (Real.sqrt_le_sqrt upper).trans ?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n/h)), Real.sqrt_nonneg ((n/h:ℕ):ℝ)]

/-- An explicit linear error at each fixed divisor for the executed closing pass.
Stopping comparisons increase the error budget by at most n. -/
theorem final_pass_error (n h : ℕ) (hh : 0<h) :
    let main := finalCoefficient h * ((n:ℝ)*Real.sqrt n)
    let M := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) 1 (by decide) : ℝ))
    let C := uniformAverage (fun p : RankPlacement n => (gapComparisonCost (gapSort p h) 1 (by decide) : ℝ))
    |M-main| ≤ 3*(h:ℝ)*n ∧ |C-main| ≤ (3*(h:ℝ)+1)*n := by
  dsimp only
  let D := integratedDifference (n/h)
  let X := Real.sqrt Real.pi/4*(Real.sqrt n /Real.sqrt h)
  have coef : 0≤Real.sqrt Real.pi/4 := by positivity
  have coehi : Real.sqrt Real.pi/4 ≤1 := by
    have b := Real.sqrt_le_sqrt Real.pi_lt_four.le
    norm_num at b
    linarith
  have fd := floor_sqrt (n:=n) hh
  have iw := integrated_error (n/h)
  have dx : D≤X ∧ X≤D+2 := by
    change D≤Real.sqrt Real.pi/4*Real.sqrt (n/h:ℕ) ∧ _≤D+1 at iw
    dsimp only [X]
    refine ⟨iw.1.trans (mul_le_mul_of_nonneg_left fd.1 coef), ?_⟩
    have t := mul_le_mul_of_nonneg_left fd.2 coef
    linarith only [t, iw.2, coehi]
  let M := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) 1 (by decide) : ℝ))
  let C := uniformAverage (fun p : RankPlacement n => (gapComparisonCost (gapSort p h) 1 (by decide) : ℝ))
  let main := finalCoefficient h*((n:ℝ)*Real.sqrt n)
  have hp : (1:ℝ)≤h := by exact_mod_cast hh
  have eq : main=(n:ℝ)*(((h:ℝ)-1)*X/2) := by dsimp [main, X, finalCoefficient]; ring
  have u := uniform_final_bounds n h hh
  change (n:ℝ)*(((h:ℝ)-1)*(D/2)-2*h)≤M ∧ M≤(n:ℝ)*(((h:ℝ)-1)*(D/2)+2*(h-1)) at u
  have left := mul_le_mul_of_nonneg_left dx.2 (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp))
  have right := mul_le_mul_of_nonneg_left dx.1 (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp))
  have ms : |M-main|≤3*(h:ℝ)*n := by
    rw [eq, abs_le]
    constructor <;> linarith only [left, right, u.1, u.2, Nat.cast_nonneg (α:=ℝ) n,
      mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp)]
  have le : M≤C := uniformAverage_mono _ _ (fun p => by
    exact_mod_cast gapComparisonCost_lower (gapSort p h) 1 (by decide))
  have upper := uniformAverage_mono
    (fun p : RankPlacement n => (gapComparisonCost (gapSort p h) 1 (by decide) : ℝ))
    (fun p => (gapInsertionCost (gapSort p h) 1 (by decide) : ℝ)+(n:ℝ))
    (fun p => by exact_mod_cast gapComparisonCost_upper (gapSort p h) 1 (by decide))
  rw [uniformAverage_add, uniformAverage_const] at upper
  change C≤M+n at upper
  change |M-main|≤_ ∧ |C-main|≤_
  refine ⟨ms, abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [(abs_le.mp ms).1, le, Nat.cast_nonneg (α:=ℝ) n]
  · linarith only [(abs_le.mp ms).2, upper]

end Shellsort.F09.FourPass
end
