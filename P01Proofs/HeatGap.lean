import P01Proofs.ReferenceRate

noncomputable section
namespace Shellsort.F09.Rate
open Real MeasureTheory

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

theorem heat_gap {lam M : ℝ} (l0 : 0≤lam) (hi : lam≤M) :
    exp (-π^2*M)/(π^2*sqrt (2*π))≤Jinf-J lam := by
  let E := exp (-π^2*M)
  have En : 0≤E := (exp_pos _).le
  have row (t : ℝ) (ht : t∈Set.Icc 0 1) :
      (∫ x : ℝ in 0..1,sqrt (V (lam*v t) x))≤π/8-E/π^2 := by
    have v0 : 0≤v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have dv := mul_nonneg l0 v0
    let a := 2/π^2*E
    have diff (x : ℝ) (hx : x∈Set.Icc 0 1) : sqrt (V (lam*v t) x)≤sqrt (v x)-a*sin (π*x)^2 := by
      have xn : 0≤v x := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
      have sum := (mode_sum (δ:=lam*v t) dv x).le_tsum 0 (fun i _ => mode_nonneg ..)
      have e0 : E≤exp (-4*π^2*(lam*v t)) := by
        apply exp_le_exp.mpr
        have h : 4*v t≤1 := by dsimp [v];nlinarith only [sq_nonneg (2*t-1)]
        nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h l0) (sq_nonneg π),mul_le_mul_of_nonneg_left hi (sq_nonneg π)]
      have m : a*sin (π*x)^2≤(2/π^2)*mode 0 (lam*v t) x := by
        simp only [a,mode,Nat.cast_zero,zero_add,one_pow,mul_one,div_one]
        rw [mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e0 (sq_nonneg _)) (by positivity)
      have bounds : V (lam*v t) x+a*sin (π*x)^2≤v x := by
        change v x-2/π^2*(∑' i,mode i (lam*v t) x)+_≤_
        linarith only [m,mul_le_mul_of_nonneg_left sum (by positivity : 0≤2/π^2)]
      have rt : sqrt (v x)≤1/2 := sqrt_le_iff.mpr ⟨by norm_num,by dsimp [v]; nlinarith only [sq_nonneg (x-1/2)]⟩
      have nn : 0≤a*sin (π*x)^2 := by dsimp [a,E];positivity
      simpa only [one_mul] using sqrt_correction xn (V_nonneg dv hx) nn bounds rt (k:=1) zero_le_one (by norm_num)
    have sqi := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (fun z => sin z^2) pi_ne_zero
    simp only [mul_zero,mul_one,smul_eq_mul,integral_sin_sq,sin_zero,cos_zero,sin_pi,cos_pi,zero_mul,sub_zero,zero_add] at sqi
    have identity : (∫ x : ℝ in 0..1,sin (π*x)^2)=1/2 := sqi.trans (by field_simp)
    have cl : Continuous (fun x => sqrt (v x)) := by unfold v;fun_prop
    have cr : Continuous (fun x => a*sin (π*x)^2) := by fun_prop
    have fi := (phase_profile_integrable l0).1 t ht
    have e := intervalIntegral.integral_mono_on zero_le_one fi (g:=fun x => sqrt (v x)-a*sin (π*x)^2) ((cl.sub cr).intervalIntegrable _ _) diff
    rw [intervalIntegral.integral_sub (f:=fun x => sqrt (v x)) (g:=fun x => a*sin (π*x)^2)
      (cl.intervalIntegrable _ _) (cr.intervalIntegrable _ _),intervalIntegral.integral_const_mul,identity,integral_sqrt_v] at e
    exact e.trans_eq (by dsimp [a];ring)
  have e := intervalIntegral.integral_mono_on zero_le_one (phase_profile_integrable l0).2
    (intervalIntegrable_const (c:=π/8-E/π^2)) row
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at e
  have a := div_le_div_of_nonneg_right e (sqrt_nonneg (2*π))
  have id : Jinf=(π/8)/sqrt (2*π) := by
    rw [Jinf_identity,sqrt_mul (by norm_num : (0:ℝ)≤2),sqrt_div (by norm_num : (0:ℝ)≤2)]
    have sq := sq_sqrt (by norm_num : 0≤(2:ℝ))
    have p := sqrt_pos.mpr pi_pos
    have q := sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
    field_simp;nlinarith only [sq]
  rw [id]
  change E/(π^2*sqrt (2*π))≤(π/8)/sqrt (2*π)-J lam
  unfold J
  rw [sub_div] at a
  rw [←div_div]
  linarith only [a]

end Shellsort.F09.Rate
end
