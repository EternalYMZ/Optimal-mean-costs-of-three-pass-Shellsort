import Shellsort.F09SecondLimit

noncomputable section
namespace Shellsort.F09Second
open Finset MeasureTheory

private def pairAverage (m M : ℕ) (t : ℝ) (F : ℕ → ℕ → ℝ) :=
  countAverage m t (fun y => countAverage M t (F y))

private theorem reflected_count (n : ℕ) (t : ℝ) (F : ℕ → ℝ) :
    countAverage n (1-t) F = countAverage n t (fun y => F (n-y)) := by
  rw [countAverage_eq_sum,countAverage_eq_sum,
    ← sum_range_reflect (fun k => countMass n k (1-t)*F k) (n+1)]
  apply sum_congr rfl
  intro k hk
  have le : k≤n := by simpa using mem_range.mp hk
  simp only [Nat.add_sub_cancel,countMass,Nat.choose_symm le,Nat.sub_sub_self le,
    sub_sub_cancel]
  ring

private theorem pair_reflect (m M : ℕ) (t : ℝ) (F : ℕ → ℕ → ℝ) :
    pairAverage m M (1-t) F = pairAverage m M t (fun y z => F (m-y) (M-z)) := by
  simp only [pairAverage,reflected_count]

private theorem pair_add (m M : ℕ) (t : ℝ) (F G : ℕ → ℕ → ℝ) :
    pairAverage m M t (fun y z => F y z+G y z) = pairAverage m M t F+pairAverage m M t G := by
  simp only [pairAverage,countAverage_eq_sum,mul_add,sum_add_distrib]

private theorem pair_one (m M : ℕ) (t : ℝ) : pairAverage m M t (fun _ _ => 1) = 1 := by
  simp only [pairAverage,countAverage,mean_const _ (bernoulliVectorWeight_sum _ _)]

private theorem pair_mono (m M : ℕ) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (F G : ℕ → ℕ → ℝ)
    (le : ∀ y≤m, ∀ z≤M, F y z ≤ G y z) : pairAverage m M t F ≤ pairAverage m M t G := by
  simp only [pairAverage,countAverage_eq_sum]
  apply sum_le_sum
  intro y hy
  apply mul_le_mul_of_nonneg_left _ (by
    unfold countMass
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _)) (pow_nonneg (sub_nonneg.mpr ht.2) _))
  apply sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left (le y (by simpa using mem_range.mp hy) z (by simpa using mem_range.mp hz))
  unfold countMass
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg ht.1 _)) (pow_nonneg (sub_nonneg.mpr ht.2) _)

private theorem pair_cont (m M : ℕ) (F : ℕ → ℕ → ℝ) :
    Continuous (fun t => pairAverage m M t F) := by
  simp only [pairAverage,countAverage_eq_sum,countMass]
  fun_prop

/-- Threshold reflection converts the mean of the directed incident count into
one half of the absolute difference, including the two possible row lengths. -/
theorem integrated_positive_reflection (m M δ : ℕ) (d : δ≤1) (lo : m+δ≤M) (hi : M≤m+δ+1) :
    |(∫ t : ℝ in 0..1, countAverage m t (fun y => countAverage M t (fun z => ((y+δ-z:ℕ):ℝ)))) -
      (∫ t : ℝ in 0..1, countDifference m M t)/2| ≤ 1/2 := by
  let F := fun (y z : ℕ) => ((y+δ-z:ℕ):ℝ)
  let R := fun (y z : ℕ) => F (m-y) (M-z)
  let D := fun (y z : ℕ) => |(y:ℝ)-z|
  let A := fun t => pairAverage m M t F
  let B := fun t => pairAverage m M t D
  have reflection (t : ℝ) : A (1-t) = pairAverage m M t R := pair_reflect m M t F
  have scalar (y z : ℕ) (hy : y≤m) (hz : z≤M) :
      D y z ≤ (F y z+R y z)+1 ∧ F y z+R y z ≤ D y z+1 := by
    have diff : |(y:ℝ)-z| = ((y-z:ℕ):ℝ)+(z-y:ℕ) := by
      by_cases h : z≤y
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),
            Nat.cast_sub h,Nat.sub_eq_zero_of_le h]
        simp
      · have h' := Nat.le_of_not_ge h
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h')), Nat.cast_sub h',
            Nat.sub_eq_zero_of_le h']; simp
    dsimp only [F,R,D]
    rw [diff]
    constructor
    · exact_mod_cast (show y-z+(z-y) ≤ y+δ-z+(m-y+δ-(M-z))+1 by omega)
    · exact_mod_cast (show y+δ-z+(m-y+δ-(M-z)) ≤ y-z+(z-y)+1 by omega)
  have point (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      B t ≤ A t + A (1-t) + 1 ∧ A t + A (1-t) ≤ B t+1 := by
    rw [reflection]
    have l := pair_mono m M t ht D (fun y z => (F y z+R y z)+1)
      (fun y hy z hz => (scalar y z hy hz).1)
    have u := pair_mono m M t ht (fun y z => F y z+R y z) (fun y z => D y z+1)
      (fun y hy z hz => (scalar y z hy hz).2)
    simp only [pair_add, pair_one] at l u
    exact ⟨l,u⟩
  have ca : Continuous A := pair_cont m M F
  have cb : Continuous B := pair_cont m M D
  have cr : Continuous (fun t : ℝ => A (1-t)) := ca.comp (continuous_const.sub continuous_id)
  have reflected_integral : (∫ t : ℝ in 0..1, A (1-t)) = ∫ t : ℝ in 0..1,A t := by
    simp [intervalIntegral.integral_comp_sub_left]
  have l := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one' ℝ) (cb.intervalIntegrable 0 1)
    (((ca.add cr).add continuous_const).intervalIntegrable 0 1) (fun t ht => (point t ht).1)
  have u := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one' ℝ) ((ca.add cr).intervalIntegrable 0 1)
    ((cb.add continuous_const).intervalIntegrable 0 1) (fun t ht => (point t ht).2)
  change (∫ t : ℝ in 0..1, B t) ≤ ∫ t : ℝ in 0..1, (A t + A (1-t)) + 1 at l
  change (∫ t : ℝ in 0..1, A t + A (1-t)) ≤ ∫ t : ℝ in 0..1, B t + 1 at u
  have ia : IntervalIntegrable A volume (0:ℝ) 1 := ca.intervalIntegrable _ _
  have ir : IntervalIntegrable (fun t:ℝ => A (1-t)) volume (0:ℝ) 1 := cr.intervalIntegrable _ _
  have ib : IntervalIntegrable B volume (0:ℝ) 1 := cb.intervalIntegrable _ _
  have ic : IntervalIntegrable (fun _:ℝ => (1:ℝ)) volume (0:ℝ) 1 := continuous_const.intervalIntegrable _ _
  have both : IntervalIntegrable (fun t:ℝ => A t+A (1-t)) volume (0:ℝ) 1 := ia.add ir
  rw [intervalIntegral.integral_add both ic,
      intervalIntegral.integral_add ia ir,
      reflected_integral,intervalIntegral.integral_const] at l
  rw [intervalIntegral.integral_add ia ir,
      intervalIntegral.integral_add ib ic,
      reflected_integral,intervalIntegral.integral_const] at u
  change |(∫ t : ℝ in 0..1,A t) - (∫ t : ℝ in 0..1,B t)/2|≤1/2
  simp only [sub_zero,smul_eq_mul,one_mul] at l u
  exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩

end Shellsort.F09Second
end
