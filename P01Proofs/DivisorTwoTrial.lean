import P01Proofs.TrialMode
import P01Proofs.DivisorTwoAttainment

noncomputable section
namespace Shellsort.F09.DivisorTwoTrial
open Real MeasureTheory

private theorem pi_square_ten : π^2≤10 := by
  have h := mul_self_lt_mul_self pi_pos.le pi_lt_d6
  nlinarith only [h]

theorem mass_lower : (49:ℝ)/1000≤mass := by
  let f := fun x : ℝ => exp (-40*x)
  have fc : Continuous f := by dsimp [f];fun_prop
  have dc : Continuous decay := by unfold decay v;fun_prop
  have pi40 : 4*π^2≤40 := by linarith only [pi_square_ten]
  have lower := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1/2)
    (fc.intervalIntegrable _ _) (dc.intervalIntegrable _ _) (fun t ht => show f t≤decay t from by
      apply exp_le_exp.mpr
      have v0 : 0≤v t := mul_nonneg ht.1 (by linarith only [ht.2] : 0≤1-t)
      have vt : v t≤t := by dsimp [v];nlinarith only [sq_nonneg t]
      nlinarith only [mul_le_mul_of_nonneg_right pi40 v0,vt])
  have reflection := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1/2) decay 1
  rw [show (1:ℝ)-1/2=1/2 by norm_num,sub_zero] at reflection
  have sym (t : ℝ) : decay (1-t)=decay t := by unfold decay v;congr 1;ring
  simp_rw [sym] at reflection
  have total := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (dc.intervalIntegrable 0 (1/2)) (dc.intervalIntegrable (1/2) 1)
  rw [←reflection] at total
  have first := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1/2) exp (by norm_num : (-40:ℝ)≠0)
  norm_num only [mul_zero,show (-40:ℝ)*(1/2)=-20 by norm_num,integral_exp,exp_zero,smul_eq_mul] at first
  change (∫ x : ℝ in 0..1/2,f x)=_ at first
  have epos := exp_pos 20
  have e2 : exp (20:ℝ)=exp 10*exp 10 := by rw [←exp_add];norm_num
  have a := add_one_le_exp (10:ℝ)
  have e50 : 50≤exp (20:ℝ) := by rw [e2];nlinarith only [a,sq_nonneg (exp 10-11)]
  have en : exp (-20:ℝ)≤1/50 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) e50
  unfold mass
  norm_num at first
  linarith only [first,lower,total,en]

/-- Independent outward rational upper trial at z=1. It uses one positive Fourier
mode in both kernels and a degree-six polynomial majorant for the smooth term. -/
theorem strict_trial : reduced 2 1 < (63837:ℝ)/100000 := by
  have pi2 := pi_square_ten
  have qd : 0<π^2 := sq_pos_of_pos pi_pos
  have jCut : (49:ℝ)/10000≤mass/π^2 := (le_div_iff₀ qd).mpr (by linarith only [pi2,mass_lower])
  have bCut : (49:ℝ)/20000≤mass/(2*π^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [pi2,mass_lower])
  have s2 : (1414213:ℝ)/1000000 ≤ sqrt 2 := le_sqrt_of_sq_le (by norm_num)
  have sp : (1772453:ℝ)/1000000 ≤ sqrt π := le_sqrt_of_sq_le (by linarith only [pi_gt_d6])
  have s2p : (2506628:ℝ)/1000000 ≤ sqrt (2*π) := le_sqrt_of_sq_le (by linarith only [pi_gt_d20])
  have s3 : (173205:ℝ)/100000 ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have poly : polynomialIntegral/sqrt 3≤(493593:ℝ)/1000000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [polynomialIntegral];linarith only [s3]
  have j : J 1≤154711/1000000 := first_J.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [jCut,pi_lt_d6,s2p]))
  have b : B 1≤277335/1000000 := first_B.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [sp,bCut,poly]))
  unfold reduced H
  norm_num only [Nat.cast_ofNat,one_pow,div_one,one_mul,show (2:ℝ)-1=1 by norm_num]
  rw [div_lt_iff₀ (by positivity)]
  linarith only [sqrt_c_bounds.2,j,b,s2]

end Shellsort.F09.DivisorTwoTrial

namespace Shellsort.F09
theorem divisor_two_enclosure :
    (61546:ℝ)/100000≤kappaTwo ∧ kappaTwo<(63837:ℝ)/100000 ∧
      (718514594:ℝ)/100000000000<kappaTwo-kappa := by
  obtain ⟨_,_,_,lo⟩ := divisor_two_attained.1
  exact ⟨divisor_two_lower_gap.1,(lo 1 zero_lt_one).trans_lt DivisorTwoTrial.strict_trial,divisor_two_lower_gap.2⟩
end Shellsort.F09
end
