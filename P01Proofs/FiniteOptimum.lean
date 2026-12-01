import P01Proofs.FiniteEntropy
import P01Proofs.LargeScaleLower
import Shellsort.ThreePassOptimalMean

/-! The finite lower bound for both minima in Appendix 06 of P01. -/
noncomputable section
namespace Shellsort.FiniteLower

theorem every_pair {n h g : ℕ} (hn : 16≤n) (hhn : h<n) (hgh : g<h) (hg : 2≤g) :
    let M := uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g (by omega) (by omega):ℝ))
    let C := uniformAverage (fun p : RankPlacement n =>
      (threePassComparisonCost p h g (by omega) (by omega):ℝ))
    (n:ℝ)*Real.sqrt n/64 ≤ M ∧ (n:ℝ)*Real.sqrt n/64 ≤ C := by
  rcases le_total n 9216 with small|large
  · exact finite_lower_moderate hn small hhn hgh hg
  · exact finite_lower_large large hhn hgh hg

theorem optimal_lower {n : ℕ} (hn : 16≤n) :
    (n:ℝ)*Real.sqrt n/64 ≤ optimalThreePassMeanShifts n hn ∧
    (n:ℝ)*Real.sqrt n/64 ≤ optimalThreePassMeanComparisons n hn := by
  have pair (w : LegalThreePassPair n) := every_pair hn w.val.1.isLt w.property.2 w.property.1
  exact ⟨Finset.le_inf' _ _ fun w _ => (pair w).1,
    Finset.le_inf' _ _ fun w _ => (pair w).2⟩

end Shellsort.FiniteLower
end
