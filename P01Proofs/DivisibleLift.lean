import P01Proofs.UniformLift
import Shellsort.ThreePassOptimalMean

noncomputable section
namespace Shellsort.F09.FourPass
open scoped BigOperators

theorem uniform_divisible {d m H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool) :
    uniformAverage (fun p : RankPlacement (d*m) => (fourCost hd hH hG b p : ℝ)) =
      d * uniformAverage (fun q : RankPlacement m => (threeCost b q H G hH hG : ℝ)) +
      uniformAverage (fun p : RankPlacement (d*m) => (passCost b (gapSort p d) 1 (by decide) : ℝ)) := by
  let μ (j : ℕ) := uniformAverage (fun q : RankPlacement j => (threeCost b q H G hH hG : ℝ))
  rw [uniform_four_pass]
  congr 1
  change (∑ r : Fin d, μ (lengthAt (d*m) d r)) = d * μ m
  have len (r : Fin d) : lengthAt (d*m) d r = m := by
    simp [lengthAt, sourceTrialLength, Nat.mul_div_cancel_left _ hd]
  simp [len, nsmul_eq_mul]

def pairFourMean {d m : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair m) : ℝ :=
  uniformAverage (fun p : RankPlacement (d*m) =>
    (fourCost hd (H:=w.val.1.val) (G:=w.val.2.val) (by have := w.property; omega)
      (by have := w.property; omega) b p : ℝ))

def pairThreeMean {m : ℕ} (b : Bool) (w : LegalThreePassPair m) : ℝ :=
  if b then threePassPairMeanComparisons w else threePassPairMeanShifts w

private theorem divisible_pair {d m : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair m) :
    pairFourMean hd b w = d * pairThreeMean b w +
      uniformAverage (fun p : RankPlacement (d*m) => (passCost b (gapSort p d) 1 (by decide) : ℝ)) := by
  unfold pairFourMean
  rw [uniform_divisible]
  cases b <;> rfl

/-- Exactly the same quotient tables minimize the four- and three-pass means on a divisible length. -/
theorem divisible_minimizers {d m : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair m) :
    (∀ v : LegalThreePassPair m, pairFourMean hd b w ≤ pairFourMean hd b v) ↔
      (∀ v : LegalThreePassPair m, pairThreeMean b w ≤ pairThreeMean b v) := by
  simp only [divisible_pair, add_le_add_iff_right, mul_le_mul_iff_right₀ (show (0:ℝ)<d by exact_mod_cast hd)]

/-- The attained finite minimum, for every m≥4, including m<16 for which the older
API has no named optimum. -/
theorem divisible_minimum {d m : ℕ} (hd : 0<d) (hm : 4≤m) (b : Bool) :
    ∃ w : LegalThreePassPair m,
      (∀ v : LegalThreePassPair m, pairThreeMean b w ≤ pairThreeMean b v) ∧
      (∀ v : LegalThreePassPair m, pairFourMean hd b w ≤ pairFourMean hd b v) ∧
      pairFourMean hd b w = d * pairThreeMean b w +
        uniformAverage (fun p : RankPlacement (d*m) => (passCost b (gapSort p d) 1 (by decide) : ℝ)) := by
  let v : LegalThreePassPair m := ⟨(⟨3,by omega⟩,⟨2,by omega⟩), by change 2≤2; decide, by change 2<3; decide⟩
  obtain ⟨w,_,best⟩ := Finset.exists_min_image Finset.univ (pairThreeMean b) ⟨v, Finset.mem_univ _⟩
  have ltall : ∀ u : LegalThreePassPair m, pairThreeMean b w ≤ pairThreeMean b u := fun u => best u (Finset.mem_univ _)
  exact ⟨w, ltall, (divisible_minimizers hd b w).mpr ltall, divisible_pair hd b w⟩

end Shellsort.F09.FourPass
end
