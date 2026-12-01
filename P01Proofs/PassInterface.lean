import Shellsort.OrdinaryWordComparisons
import Shellsort.WordShiftDistance
import Shellsort.F09ScalePenalty

noncomputable section
namespace Shellsort.F09.Paper

/-- All assertions of the deterministic one-pass proposition, for one input
permutation, before any averaging or assumption on the input distribution. -/
theorem one_pass_interface {n : ℕ} (p : RankPlacement n) (k : ℕ) (hk : 0<k) :
    let I := gapInversions p k
    let M := gapInsertionCost p k hk
    let C := gapComparisonCost p k hk
    let F := chainFootrule p k
    let S := gapSort p k
    M=I ∧ I≤C ∧ C≤I+(n-min n k) ∧ (I:ℝ)≤F ∧ F≤2*(I:ℝ) ∧
    (k:ℝ)*F=transport p S ∧ footrule S≤footrule p ∧
    |footrule p-footrule S|≤(k:ℝ)*F ∧ (k:ℝ)*F≤footrule p+footrule S := by
  dsimp only
  have eq := gapInsertionCost_eq_gapInversions p k hk
  have scan := gapComparisonCost_scan_bounds p k hk
  have tr := gapSort_transport_eq_mul_chainFootrule p k hk
  have dec := gapSort_footrule_le p k
  rw [eq] at scan
  refine ⟨eq,(le_max_left ..).trans scan.1,by rw [show n-min n k=n-k by omega]; exact scan.2,gapInversions_le_chainFootrule p k hk,
    by simpa only [←eq] using chainFootrule_le_twice_gapInsertionCost p k hk,tr.symm,dec,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr dec),←tr]
    linarith only [footrule_triangle p (gapSort p k)]
  · rw [←tr]
    exact transport_le_footrules ..

end Shellsort.F09.Paper
end
