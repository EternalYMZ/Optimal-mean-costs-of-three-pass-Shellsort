import P01Proofs.TrialPolynomial

noncomputable section
namespace Shellsort.F09.DivisorTwoTrial
open Real MeasureTheory

def decay (t : ℝ) := exp (-4*π^2*v t)

private theorem dc : Continuous decay := by unfold decay v;fun_prop

def mass := ∫ t : ℝ in 0..1,decay t

private theorem sqrt_correction {x y δ k h : ℝ} (x0 : 0≤x) (y0 : 0≤y) (dn : 0≤δ)
    (diff : y+δ≤x) (cap : sqrt x≤h) (kn : 0≤k) (scale : k*(2*h)≤1) :
    sqrt y≤sqrt x-k*δ := by
  have sy := sqrt_le_sqrt (show y≤x by linarith)
  have upper : k*(sqrt x+sqrt y)≤1 := by
    apply le_trans _ scale
    apply mul_le_mul_of_nonneg_left _ kn;linarith
  have id : (sqrt x+sqrt y)*(sqrt x-sqrt y)=x-y := by nlinarith only [sq_sqrt x0,sq_sqrt y0]
  have z := mul_le_mul_of_nonneg_right upper (sub_nonneg.mpr sy)
  rw [mul_assoc,id,one_mul] at z
  linarith only [z,mul_le_mul_of_nonneg_left diff kn]

theorem first_J : J 1≤(π/8-mass/π^2)/sqrt (2*π) := by
  have row (t : ℝ) (ht : t∈Set.Icc 0 1) :
      (∫ x : ℝ in 0..1,sqrt (V (1*v t) x))≤π/8-decay t/π^2 := by
    have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    let a := 2/π^2*decay t
    have diff (x : ℝ) (hx : x∈Set.Icc 0 1) : sqrt (V (v t) x)≤sqrt (v x)-a*sin (π*x)^2 := by
      have xn : 0≤v x := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
      have sum := (mode_sum (δ:=v t) v0 x).le_tsum 0 (fun i _ => mode_nonneg ..)
      have m : a*sin (π*x)^2=(2/π^2)*mode 0 (v t) x := by simp [a,decay,mode];ring
      have bounds : V (v t) x+a*sin (π*x)^2≤v x := by
        rw [m];change v x-2/π^2*(∑' i,mode i (v t) x)+_≤_
        linarith only [mul_le_mul_of_nonneg_left sum (by positivity : 0≤2/π^2)]
      have rt : sqrt (v x)≤1/2 := sqrt_le_iff.mpr ⟨by norm_num,by dsimp [v]; nlinarith only [sq_nonneg (x-1/2)]⟩
      have nn : 0≤a*sin (π*x)^2 := by dsimp [a,decay];positivity
      simpa only [one_mul] using sqrt_correction xn (V_nonneg v0 hx) nn bounds rt (k:=1) zero_le_one (by norm_num)
    have sqi := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (fun z => sin z^2) pi_ne_zero
    simp only [mul_zero,mul_one,smul_eq_mul,integral_sin_sq,sin_zero,cos_zero,sin_pi,cos_pi,zero_mul,sub_zero,zero_add] at sqi
    have identity : (∫ x : ℝ in 0..1,sin (π*x)^2)=1/2 := sqi.trans (by field_simp)
    have cl : Continuous (fun x => sqrt (v x)) := by unfold v;fun_prop
    have cr : Continuous (fun x => a*sin (π*x)^2) := by fun_prop
    have fi := (phase_profile_integrable (lam:=1) zero_le_one).1 t ht
    rw [one_mul] at fi ⊢
    have e := intervalIntegral.integral_mono_on zero_le_one fi (g:=fun x => sqrt (v x)-a*sin (π*x)^2) ((cl.sub cr).intervalIntegrable _ _) diff
    rw [intervalIntegral.integral_sub (f:=fun x => sqrt (v x)) (g:=fun x => a*sin (π*x)^2)
      (cl.intervalIntegrable _ _) (cr.intervalIntegrable _ _),intervalIntegral.integral_const_mul,identity,integral_sqrt_v] at e
    exact e.trans_eq (by dsimp [a];ring)
  unfold J
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have cr : Continuous (fun t => π/8-decay t/π^2) := continuous_const.sub (dc.div_const _)
  have e := intervalIntegral.integral_mono_on zero_le_one (phase_profile_integrable (lam:=1) zero_le_one).2
    (cr.intervalIntegrable _ _) row
  rw [intervalIntegral.integral_sub (f:=fun _ => π/8) (g:=fun t => decay t/π^2)
    intervalIntegrable_const ((dc.div_const _).intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_div] at e
  simpa only [mass,sub_zero,one_smul] using e

theorem first_B : B 1≤(polynomialIntegral/sqrt 3-(5/6)*(mass/(2*π^2)))/sqrt π := by
  let k := (5/6:ℝ)/(2*π^2)
  have point (t : ℝ) (ht : t∈Set.Icc 0 1) :
      sqrt (v t+W (v t))≤sqrt (v t+1/12)-k*decay t := by
    have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    let f := fun i : ℕ => exp (-4*π^2*((i:ℝ)+1)^2*v t)/((i:ℝ)+1)^2
    have hs : Summable f := by
      apply Summable.of_norm_bounded weight_sum.summable;intro i
      dsimp [f,weight];rw [abs_of_nonneg (by positivity)];apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply exp_le_one_iff.mpr;nlinarith only [mul_nonneg (sq_nonneg π) (mul_nonneg (sq_nonneg ((i:ℝ)+1)) v0)]
    have m := hs.le_tsum 0 (fun i _ => (by dsimp [f];positivity : 0≤f i))
    have fz : f 0=decay t := by simp [f,decay]
    rw [fz] at m
    have diff : (v t+W (v t))+1/(2*π^2)*decay t≤v t+1/12 := by
      change v t+(1/12-1/(2*π^2)*(∑' i,f i))+_≤_
      linarith only [mul_le_mul_of_nonneg_left m (by positivity : 0≤1/(2*π^2))]
    have rt : sqrt (v t+1/12)≤3/5 := sqrt_le_iff.mpr ⟨by norm_num,by unfold v;nlinarith only [sq_nonneg (t-1/2)]⟩
    have nn : 0≤1/(2*π^2)*decay t := by unfold decay;positivity
    exact (sqrt_correction (by positivity) (add_nonneg v0 (W_nonneg v0)) nn diff rt (k:=5/6) (by norm_num) (by norm_num)).trans_eq (by dsimp [k];ring)
  have cl : Continuous (fun t => sqrt (v t+1/12)) := by unfold v;fun_prop
  have cr : Continuous (fun t => k*decay t) := continuous_const.mul dc
  have fi := scaled_integrable (z:=1) zero_lt_one
  change IntervalIntegrable (fun t => 1*sqrt (1/(1:ℝ)^2*v t+W (1/(1:ℝ)^2*v t))) volume 0 1 at fi
  norm_num only [one_pow,div_one,one_mul] at fi
  have e := intervalIntegral.integral_mono_on zero_le_one fi (g:=fun t => sqrt (v t+1/12)-k*decay t) ((cl.sub cr).intervalIntegrable _ _) point
  rw [intervalIntegral.integral_sub (f:=fun t => sqrt (v t+1/12)) (g:=fun t => k*decay t)
    (cl.intervalIntegrable _ _) (cr.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at e
  unfold B L
  simp only [one_pow,div_one,one_mul]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact (e.trans (sub_le_sub_right polynomial_bound _)).trans_eq (by dsimp [mass,k];ring)

end Shellsort.F09.DivisorTwoTrial
end
