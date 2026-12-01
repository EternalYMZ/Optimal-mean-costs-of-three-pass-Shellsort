import P01Proofs.FinalPassLimit
import Shellsort.F09CriticalResults

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology BigOperators

def fixedPairMean (n H G : ℕ) (hH : 0<H) (hG : 0<G) (b : Bool) : ℝ :=
  uniformAverage (fun p : RankPlacement n => (threeCost b p H G hH hG : ℝ))

theorem ragged_formula {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool) :
    uniformAverage (fun p : RankPlacement n => (fourCost hd hH hG b p : ℝ)) =
      ((d:ℝ)-(n%d:ℕ))*fixedPairMean (n/d) H G hH hG b +
      (n%d:ℕ)*fixedPairMean (n/d+1) H G hH hG b + tailMean n d b := by
  rw [uniform_four_pass]
  congr 1
  let r : Fin d := ⟨n%d, Nat.mod_lt _ hd⟩
  let μ (m : ℕ) := fixedPairMean m H G hH hG b
  change (∑ s : Fin d, μ (lengthAt n d s)) = ((d:ℝ)-r.val)*μ (n/d) + r.val*μ (n/d+1)
  have each (s : Fin d) : μ (lengthAt n d s) =
      (if s<r then μ (n/d+1)-μ (n/d) else 0)+μ (n/d) := by
    by_cases test : s<r
    · have val : s.val<n%d := test
      simp [lengthAt, sourceTrialLength, test, val]
    · have val : ¬s.val<n%d := test
      simp [lengthAt, sourceTrialLength, test, val]
  simp_rw [each, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have count : (Finset.univ.filter (fun s : Fin d => s<r)).card = r.val := by
    rw [show Finset.univ.filter (fun s : Fin d => s<r) = Finset.Iio r by ext; simp]
    exact Fin.card_Iio r
  rw [count]
  ring

def promote {m : ℕ} (w : LegalThreePassPair m) : LegalThreePassPair (m+1) :=
  ⟨(w.val.1.castSucc, w.val.2.castSucc), w.property⟩

private theorem next_ratio (M : ℕ → ℕ) (grow : Tendsto M atTop atTop) :
    Tendsto (fun i => (M i:ℝ)/(M i+1)) atTop (𝓝 1) := by
  have inf : Tendsto (fun i => (M i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
      (tendsto_natCast_atTop_atTop.comp grow)
  have zero : Tendsto (fun i => 1/((M i:ℝ)+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop inf
  apply (show Tendsto (fun i => 1-1/((M i:ℝ)+1)) atTop (𝓝 1) by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub zero).congr
  intro i
  field_simp
  ring

theorem promote_scales {M : ℕ → ℕ} (grow : Tendsto M atTop atTop)
    (u : ∀ i, LegalThreePassPair (M i)) {a z : ℝ}
    (asymA : Tendsto (fun i => scaleA (u i)) atTop (𝓝 a))
    (asymB : Tendsto (fun i => scaleB (u i)) atTop (𝓝 z)) :
    Tendsto (fun i => scaleA (promote (u i))) atTop (𝓝 a) ∧
      Tendsto (fun i => scaleB (promote (u i))) atTop (𝓝 z) := by
  have rat := next_ratio M grow
  have ra : Tendsto (fun i => Real.sqrt (M i) / Real.sqrt (M i+1:ℕ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_add_one, ← Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_one]
      using Real.continuous_sqrt.continuousAt.tendsto.comp rat
  have rb : Tendsto (fun i => Real.sqrt (Real.sqrt (M i)) / Real.sqrt (Real.sqrt (M i+1:ℕ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, ← Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_one]
      using Real.continuous_sqrt.continuousAt.tendsto.comp ra
  constructor
  · apply (show Tendsto _ atTop (𝓝 a) by simpa only [mul_one] using asymA.mul ra).congr'
    filter_upwards [grow.eventually_ge_atTop 1] with i hi
    change ((u i).val.1.val:ℝ) / Real.sqrt (M i) * _ = ((u i).val.1.val:ℝ)/Real.sqrt (M i+1:ℕ)
    have sp := Real.sqrt_pos.2 (show (0:ℝ)<M i by exact_mod_cast hi)
    field_simp
  · apply (show Tendsto _ atTop (𝓝 z) by simpa only [mul_one] using asymB.mul rb).congr'
    filter_upwards [grow.eventually_ge_atTop 1] with i hi
    change ((u i).val.2.val:ℝ) / Real.sqrt (Real.sqrt (M i)) * _ =
      ((u i).val.2.val:ℝ)/Real.sqrt (Real.sqrt (M i+1:ℕ))
    have sp := Real.sqrt_pos.2 (Real.sqrt_pos.2 (show (0:ℝ)<M i by exact_mod_cast hi))
    field_simp

end Shellsort.F09.FourPass
end
