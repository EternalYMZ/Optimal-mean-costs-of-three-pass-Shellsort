import Shellsort.FirstPassUpper
import Shellsort.F09CertificateAnalysis

noncomputable section
namespace Shellsort.FiniteLower
open Real F09 Finset
open scoped BigOperators

private theorem upper_tag {n h : ℕ} (hh : 0<h) (i : Fin n) :
    uniformAverage (fun p : RankPlacement n => |((gapSort p h (p.symm i)).val:ℝ)-((p.symm i).val:ℝ)|)≤
      (h:ℝ)-1+(π/8)*sqrt ((n:ℝ)*h) := by
  let f : TaggedSubset i → ℝ := fun b => |firstPassSubsetDisplacement h i b.val|
  let X := firstPassBitDisplacement h i
  let F := fun z : Fin n → Bool => |X z|
  have full (t : ℝ) :
      mean (bernoulliVectorWeight t n) F =
      mean (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
        (fun x => f ((omittedBitsSubsetEquiv i) x)) := by
    rw [← bernoulli_mean_add_dummy]
    unfold F X f
    simp_rw [← fullBits_onePass_displacement]
    rfl
  simp_rw [actual_onePass_tag_displacement _ h hh i]
  change uniformAverage (fun p : RankPlacement n => f (tagLowerState p i))≤_
  rw [uniform_tagged_bernoulli_mixture]
  simp_rw [←full]
  let D := sqrt ((n:ℝ)*h)
  have hr : 1≤(h:ℝ) := by exact_mod_cast hh
  have point (t : ℝ) (ht : t∈Set.Icc 0 1) :
      mean (bernoulliVectorWeight t n) F≤(h:ℝ)-1+sqrt (v t)*D := by
    let w := bernoulliVectorWeight t n
    have w0 := bernoulliVectorWeight_nonneg t ht n
    have w1 := bernoulliVectorWeight_sum t n
    have hv : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have var := firstPassBitDisplacement_variance h i t
    have cap := mul_le_mul_of_nonneg_left (firstPassCoefficient_sq_sum_bound h hh i) hv
    have meanCap := abs_le.mp (firstPassBitDisplacement_mean_bound h hh i t ht)
    change -((h:ℝ)-1)≤mean w X ∧ mean w X≤(h:ℝ)-1 at meanCap
    have sq : (mean w X)^2≤((h:ℝ)-1)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr meanCap.2) (by linarith only [meanCap.1] : 0≤(h:ℝ)-1+mean w X)]
    have vcap : centeredSecond w X≤v t*((n:ℝ)*h) := var.trans_le cap
    have scale : (sqrt (v t)*D)^2=v t*((n:ℝ)*h) := by rw [mul_pow,sq_sqrt hv,show D^2=(n:ℝ)*h from sq_sqrt (by positivity)]
    apply absMean_le_of_second w X w0 w1 _ (add_nonneg (sub_nonneg.mpr hr) (by dsimp [D]; positivity))
    nlinarith only [centeredSecond_identity w X w1,sq,vcap,scale,
      mul_nonneg (sub_nonneg.mpr hr) (show 0≤sqrt (v t)*D by dsimp [D]; positivity)]
  have av := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) zero_le_one
    ((bernoulli_product_mean_continuous F).intervalIntegrable _ _) (show IntervalIntegrable (fun t : ℝ => (h:ℝ)-1+sqrt (v t)*D) _ 0 1 by
      apply Continuous.intervalIntegrable; unfold v; fun_prop) point
  apply av.trans_eq
  rw [intervalIntegral.integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; unfold v; fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_sqrt_v]
  simp [D]

/-- Exact pi/8 upper coefficient from the physical threshold variance. -/
theorem first_footrule_upper (n h : ℕ) (hh : 0<h) :
    uniformAverage (n:=n) (fun p => footrule (gapSort p h))≤
      (n:ℝ)*((h:ℝ)-1+(π/8)*sqrt ((n:ℝ)*h)) := by
  rw [uniform_onePass_footrule_by_original_positions]
  exact (sum_le_sum (fun i _ => upper_tag hh i)).trans_eq (by simp; ring)

end Shellsort.FiniteLower
end
