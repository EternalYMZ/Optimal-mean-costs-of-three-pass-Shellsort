import P01Proofs.FinalPassRate
import P01Proofs.DivisibleLift

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology

def tailMean (n d : ℕ) (b : Bool) : ℝ :=
  uniformAverage (fun p : RankPlacement n => (passCost b (gapSort p d) 1 (by decide) : ℝ))

theorem final_limit (N : ℕ → ℕ) (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d) (b : Bool) :
    Tendsto (fun i => tailMean (N i) d b / ((N i:ℝ)*Real.sqrt (N i))) atTop (𝓝 (finalCoefficient d)) := by
  let A : ℝ := 3*(d:ℝ)+1
  have err (n : ℕ) : |tailMean n d b - finalCoefficient d*((n:ℝ)*Real.sqrt n)| ≤ A*n := by
    have q := final_pass_error n d hd
    cases b
    · change _ ≤ (3*(d:ℝ)+1)*n
      exact q.1.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    · exact q.2
  have root := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have zero : Tendsto (fun i => A / Real.sqrt (N i)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using (tendsto_const_nhds (x:=finalCoefficient d)).sub zero)
    (by simpa only [add_zero] using (tendsto_const_nhds (x:=finalCoefficient d)).add zero)
  all_goals
    filter_upwards [grow.eventually_ge_atTop 1] with i ni
    have np : (0:ℝ)<N i := by exact_mod_cast ni
    have sp := Real.sqrt_pos.2 np
    have e := abs_le.mp (err (N i))
    first
    | apply (le_div_iff₀ (mul_pos np sp)).mpr
      field_simp [sp.ne']
      nlinarith only [e.1]
    | apply (div_le_iff₀ (mul_pos np sp)).mpr
      field_simp [sp.ne']
      nlinarith only [e.2]

def threeMinimum (m : ℕ) (hm : 16≤m) (b : Bool) : ℝ :=
  if b then optimalThreePassMeanComparisons m hm else optimalThreePassMeanShifts m hm

theorem threeMin_eq {m : ℕ} (hm : 16≤m) (b : Bool) (w : LegalThreePassPair m)
    (opt : ∀ v : LegalThreePassPair m, pairThreeMean b w ≤ pairThreeMean b v) :
    threeMinimum m hm b = pairThreeMean b w := by
  cases b
  · change optimalThreePassMeanShifts m hm = threePassPairMeanShifts w
    unfold optimalThreePassMeanShifts
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ w)
    · exact Finset.le_inf' _ _ (fun v _ => opt v)
  · change optimalThreePassMeanComparisons m hm = threePassPairMeanComparisons w
    unfold optimalThreePassMeanComparisons
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ w)
    · exact Finset.le_inf' _ _ (fun v _ => opt v)

/-- For m≥16 this optimum uses the same named finite three-pass minima as F09. -/
theorem divisible_value {d m : ℕ} (hd : 0<d) (hm : 16≤m) (b : Bool) (w : LegalThreePassPair m)
    (best : ∀ v : LegalThreePassPair m, pairFourMean hd b w ≤ pairFourMean hd b v) :
    pairFourMean hd b w = d*threeMinimum m hm b + tailMean (d*m) d b := by
  have opt := (divisible_minimizers hd b w).1 best
  rw [threeMin_eq hm b w opt]
  unfold pairFourMean
  rw [uniform_divisible]
  cases b <;> rfl

/-- Transfer any verified leading coefficient of the true quotient minimum to the true
finite optimum on divisible lengths. -/
theorem divisible_limit_of_three {M : ℕ → ℕ} (grow : Tendsto M atTop atTop)
    (hm : ∀ i, 16≤M i) {d : ℕ} (hd : 0<d) (b : Bool) (w : ∀ i, LegalThreePassPair (M i))
    (best : ∀ i (v : LegalThreePassPair (M i)), pairFourMean hd b (w i) ≤ pairFourMean hd b v)
    {K : ℝ} (three : Tendsto (fun i => threeMinimum (M i) (hm i) b / ((M i:ℝ)*Real.sqrt (M i)))
      atTop (𝓝 K)) :
    Tendsto (fun i => pairFourMean hd b (w i) / (((d*M i:ℕ):ℝ)*Real.sqrt (d*M i:ℕ)))
      atTop (𝓝 (K/Real.sqrt d + finalCoefficient d)) := by
  have grow' : Tendsto (fun i => d*M i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hd) grow
  have tail := final_limit (fun i => d*M i) grow' hd b
  apply ((three.div_const (Real.sqrt d)).add tail).congr
  intro i
  rw [divisible_value hd (hm i) b (w i) (best i)]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d)]
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have mp : (0:ℝ)<M i := by exact_mod_cast (show 0<M i by have := hm i; omega)
  field_simp

end Shellsort.F09.FourPass
end
