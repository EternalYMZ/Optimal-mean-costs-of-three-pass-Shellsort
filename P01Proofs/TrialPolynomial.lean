import Shellsort.F09CertificateFourier

noncomputable section
namespace Shellsort.F09.DivisorTwoTrial
open Real MeasureTheory

private def P (x : ℝ) := (2048+-1024*x^1+-256*x^2+-128*x^3+-80*x^4+-56*x^5+-42*x^6)/2048

private theorem root_upper {x : ℝ} (h0 : 0≤x) (h1 : x≤1) : sqrt (1-x)≤P x := by
  have pn : 0≤P x := by unfold P; linarith only [h1,pow_le_one₀ h0 h1 (n:=2),pow_le_one₀ h0 h1 (n:=3),pow_le_one₀ h0 h1 (n:=4),pow_le_one₀ h0 h1 (n:=5),pow_le_one₀ h0 h1 (n:=6)]
  apply (sqrt_le_iff).mpr ⟨pn,?_⟩
  have eq : P x^2-(1-x)=(135168*x^7+42240*x^8+19712*x^9+9856*x^10+4704*x^11+1764*x^12)/(2048:ℝ)^2 := by unfold P;ring
  exact sub_nonneg.mp (eq ▸ (by positivity : 0≤(135168*x^7+42240*x^8+19712*x^9+9856*x^10+4704*x^11+1764*x^12)/(2048:ℝ)^2))

private def envelope (t : ℝ) := P ((3/4)*(2*t-1)^2)/sqrt 3

private theorem env_cont : Continuous envelope := by unfold envelope P;fun_prop

private theorem envelope_bound (t : ℝ) (ht : t∈Set.Icc 0 1) : sqrt (v t+1/12)≤envelope t := by
  let x := (3/4:ℝ)*(2*t-1)^2
  have h0 : 0≤x := by dsimp [x];positivity
  have h1 : x≤1 := by dsimp [x];nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  change sqrt (v t+1/12)≤P x/sqrt 3
  apply (le_div_iff₀ (by positivity)).mpr
  rw [←sqrt_mul (by unfold v; nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)] : 0≤v t+1/12),
    show (v t+1/12)*3=1-x by dsimp [v,x];ring]
  exact root_upper h0 h1

def polynomialIntegral : ℝ := ((2048:ℝ)*(3/4)^0/1+(-1024:ℝ)*(3/4)^1/3+(-256:ℝ)*(3/4)^2/5+(-128:ℝ)*(3/4)^3/7+(-80:ℝ)*(3/4)^4/9+(-56:ℝ)*(3/4)^5/11+(-42:ℝ)*(3/4)^6/13)/2048

theorem polynomial_bound : (∫ t : ℝ in 0..1,sqrt (v t+1/12))≤polynomialIntegral/sqrt 3 := by
  have upper := intervalIntegral.integral_mono_on (μ:=volume) (zero_le_one : (0:ℝ)≤1)
    ((by unfold v;fun_prop : Continuous (fun t => sqrt (v t+1/12))).intervalIntegrable _ _) (env_cont.intervalIntegrable _ _) envelope_bound
  apply upper.trans_eq
  unfold envelope
  rw [intervalIntegral.integral_div]
  congr 1
  let prim := fun t : ℝ => ((2048:ℝ)*(3/4)^0/(2*1)*(2*t-1)^1+(-1024:ℝ)*(3/4)^1/(2*3)*(2*t-1)^3+(-256:ℝ)*(3/4)^2/(2*5)*(2*t-1)^5+(-128:ℝ)*(3/4)^3/(2*7)*(2*t-1)^7+(-80:ℝ)*(3/4)^4/(2*9)*(2*t-1)^9+(-56:ℝ)*(3/4)^5/(2*11)*(2*t-1)^11+(-42:ℝ)*(3/4)^6/(2*13)*(2*t-1)^13)/2048
  have drv (t : ℝ) : HasDerivAt prim (P ((3/4)*(2*t-1)^2)) t := by
    unfold prim P
    have affine := ((hasDerivAt_id t).const_mul (2:ℝ)).sub_const 1
    have a0 := (affine.pow 1).const_mul ((2048:ℝ)*(3/4)^0/(2*1))
    have a1 := (affine.pow 3).const_mul ((-1024:ℝ)*(3/4)^1/(2*3))
    have a2 := (affine.pow 5).const_mul ((-256:ℝ)*(3/4)^2/(2*5))
    have a3 := (affine.pow 7).const_mul ((-128:ℝ)*(3/4)^3/(2*7))
    have a4 := (affine.pow 9).const_mul ((-80:ℝ)*(3/4)^4/(2*9))
    have a5 := (affine.pow 11).const_mul ((-56:ℝ)*(3/4)^5/(2*11))
    have a6 := (affine.pow 13).const_mul ((-42:ℝ)*(3/4)^6/(2*13))
    convert! (((((((a0.add a1).add a2).add a3).add a4).add a5).add a6).div_const (2048:ℝ)) using 1; simp only [id_eq,mul_one]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => drv t)
    ((by unfold P;fun_prop : Continuous (fun t : ℝ => P ((3/4)*(2*t-1)^2))).intervalIntegrable _ _)]
  norm_num [prim,polynomialIntegral]

end Shellsort.F09.DivisorTwoTrial
end
