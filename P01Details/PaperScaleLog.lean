import Shellsort.F09ScalePenalty
import Shellsort.F09CertificateAnalysis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section
namespace Shellsort.F09
open Real Finset Set

private theorem square_log {t : ℝ} (tp : 0<t) : (log t)^2≤(t-1)^2/t := by
  let x := log t
  let f := fun n : ℕ => x^(2*n)/(Nat.factorial (2*n):ℝ)
  have h (n : ℕ) : 0≤f n := by
    dsimp [f];rw [pow_mul]; positivity
  have part := (hasSum_cosh x).summable.sum_le_tsum (range 2) (fun n _ => h n)
  rw [(hasSum_cosh x).tsum_eq,sum_range_succ,sum_range_succ,sum_range_zero] at part
  norm_num [f, x, Nat.factorial] at part
  rw [cosh_eq,exp_neg,exp_log tp] at part
  apply (le_div_iff₀ tp).mpr
  have m := mul_le_mul_of_nonneg_right part tp.le
  field_simp at m
  nlinarith only [m]

/-- A coprime near-minimizing scale lies logarithmically close to its balanced
scale, even when several shapes minimize the reduced cost. -/
theorem paper_log_scale_penalty {a b η : ℝ} (ap : 0<a) (bp : 0<b)
    (budget : K 1 a b≤kappa+η) :
    let z := shape 1 a b
    let balanced := (1/2)*sqrt (z/c)
    |log (a/balanced)|≤2*sqrt (balanced*η) := by
  let z := shape 1 a b
  let s := sqrt (c/z)
  let balanced := (1/2)*sqrt (z/c)
  let t := a/balanced
  have zp : 0<z := shape_pos (by decide) ap bp
  have sp : 0<s := sqrt_pos.mpr (div_pos c_pos zp)
  have bat : 0<balanced := by dsimp [balanced];positivity [c_pos]
  have tp : 0<t := div_pos ap bat
  have sq : sqrt (z/c)*s=1 := by
    dsimp [s];rw [←sqrt_mul (div_nonneg zp.le c_pos.le),show z/c*(c/z)=1 by field_simp [c_pos.ne'],sqrt_one]
  have norm : 2*balanced*s=1 := by dsimp [balanced];linarith only [sq]
  have tform : 2*a*s=t := by
    dsimp only [t];apply (eq_div_iff bat.ne').mpr
    linarith only [congrArg (fun y : ℝ => a*y) norm]
  have penalty := fixed_shape_scale_penalty (d:=1) (by decide) ap bp (show shape 1 a b=z from rfl)
  change K 1 a b-reduced 1 z=sqrt (c/((1:ℝ)*z))/2*((2*a*sqrt (c/((1:ℝ)*z))-1)^2/(2*a*sqrt (c/((1:ℝ)*z)))) at penalty
  rw [one_mul,reduced_one] at penalty
  change K 1 a b-H z=s/2*((2*a*s-1)^2/(2*a*s)) at penalty
  rw [tform] at penalty
  have lowerSet : BddBelow (H '' Ioi 0) := ⟨0,by rintro _ ⟨q,hq,rfl⟩;exact H_nonneg hq⟩
  have lower : kappa≤H z := csInf_le lowerSet ⟨z,zp,rfl⟩
  have cost : s/2*((t-1)^2/t)≤η := by linarith only [budget,lower,penalty]
  have logCost := (mul_le_mul_of_nonneg_left (square_log tp) (by positivity : 0≤s/2)).trans cost
  have bound := mul_le_mul_of_nonneg_left logCost (show 0≤4*balanced by positivity)
  have term : 4*balanced*(s/2*(log t)^2)=(log t)^2 := by
    calc _ = (2*balanced*s)*(log t)^2 := by ring
         _ = _ := by rw [norm,one_mul]
  rw [term] at bound
  have b0 : 0≤balanced*η := by nlinarith only [bound,sq_nonneg (log t)]
  change |log t|≤2*sqrt (balanced*η)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt b0]
  linarith only [bound]
end Shellsort.F09
end
