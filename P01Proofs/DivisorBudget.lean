import P01Proofs.LiftBudget
import Shellsort.OnePassFluctuationLower
import Shellsort.WordShiftDistance

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology

theorem divisor_cost_floor {n d : ℕ} (hd : 2≤d) (b : Bool)
    (w : LegalThreePassPair (maxClass n d (by omega))) :
    sizeScale n * Real.sqrt d / 2048 ≤ liftedMean (by omega : 0<d) b w := by
  have lg := (legal_scaled_iff (n:=n) (by omega : 0<d)).mpr w.val.1.isLt
  have first : 0<w.val.1.val := by have := w.property; omega
  have dn : d≤n := (Nat.le_mul_of_pos_right d first).trans lg.le
  have low := uniform_onePass_footrule_fluctuation_lower n d hd dn
  have tail : uniformAverage (fun p : RankPlacement n => footrule (gapSort p d)) ≤ 2*tailMean n d b := by
    unfold tailMean
    rw [← uniformAverage_const_mul]
    apply uniformAverage_mono
    intro p
    let q := gapSort p d
    have z : footrule (Equiv.refl (Fin n)) = 0 := by simp [footrule,transport]
    have t := footrule_le_wordShiftDistance q [⟨1,by decide⟩]
    simp only [List.map_cons, List.map_nil, sortWord, wordShiftDistance, gapSort_one, z,
      Nat.cast_one, one_mul, add_zero, zero_add] at t
    change footrule q ≤ 2*(passCost b q 1 (by decide):ℝ)
    cases b
    · exact t
    · exact t.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (gapComparisonCost_lower q 1 (by decide))) (by norm_num))
  have all : tailMean n d b ≤ liftedMean (by omega : 0<d) b w := by
    unfold liftedMean
    rw [uniform_four_pass]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => by unfold uniformAverage; positivity))
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at low
  dsimp [sizeScale]
  linarith only [low,tail,all]

theorem bounded_divisor {n d : ℕ} (hd : 2≤d) (b : Bool)
    (w : LegalThreePassPair (maxClass n d (by omega))) {C : ℝ}
    (pay : liftedMean (by omega : 0<d) b w ≤ C*sizeScale n) :
    d ≤ ⌈(2048*C)^2⌉₊ := by
  have nz : 0<n := lt_of_le_of_lt (Nat.zero_le _) ((legal_scaled_iff (by omega : 0<d)).mpr w.val.1.isLt)
  have sz : 0<sizeScale n := mul_pos (by exact_mod_cast nz) (Real.sqrt_pos.2 (by exact_mod_cast nz))
  have f := (divisor_cost_floor hd b w).trans pay
  have re : sizeScale n * Real.sqrt d ≤ sizeScale n*(2048*C) := by linarith only [f]
  have rt := (mul_le_mul_iff_right₀ sz).mp re
  have ds := mul_self_le_mul_self (Real.sqrt_nonneg _) rt
  have d' : (d:ℝ) ≤ (2048*C)^2 := by simpa only [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] using ds
  exact_mod_cast d'.trans (Nat.le_ceil _)

end Shellsort.F09.FourPass
end
