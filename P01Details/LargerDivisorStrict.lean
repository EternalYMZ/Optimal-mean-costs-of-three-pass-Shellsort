import P01Proofs.ClockTransfer
import Shellsort.F09CertificateKnots
import Shellsort.F09ScalePenalty

noncomputable section
namespace Shellsort.F09.LargerDivisor
open Real Set MeasureTheory

private def j : ℝ := 15369822/100000000
private def c0 : ℝ := 22155672/100000000

private theorem H_column (Q : QuadratureBounds) {z u T : ℝ} (zp : 0<z) (hzu : z≤u) (hu : u≤1)
    (kp : 0≤T-j*u) (kc : (T-j*u)^2*u≤c0)
    (margin : 2*(T-j*u)*j+j^2≤(T-j*u)^2) : T≤H z := by
  let k := T-j*u
  have jp : 0≤j := by norm_num [j]
  have zu : 0≤u-z := sub_nonneg.mpr hzu
  have bound : 2*z*k*j+z*j^2*(u-z)≤k^2 := by
    calc
      _ ≤ 2*1*k*j+1*j^2*1 := by gcongr <;> linarith
      _ ≤ _ := by linarith only [margin]
  have sq : (k+j*(u-z))^2≤c/z := by
    apply (le_div_iff₀ zp).mpr
    have cl : c0≤c := c_lower.le
    nlinarith only [kc,cl,mul_nonneg zu (sub_nonneg.mpr bound)]
  have heat : (1:ℝ)≤1/z^2 := (one_le_div (sq_pos_of_pos zp)).mpr
    (by nlinarith only [mul_nonneg (show 0≤1-z by linarith) (show 0≤1+z by linarith)])
  have lo : j≤J 1 := by
    have x := Q.j1
    norm_num at x
    dsimp [j];linarith only [x]
  have jb := mul_le_mul_of_nonneg_left (lo.trans (Rate.profiles_increasing zero_le_one heat).1) zp.le
  unfold H
  dsimp [k] at *
  linarith only [le_sqrt_of_sq_le sq,jb]

private theorem W_anchor {z : ℝ} (zp : 0<z) (zu : z≤1) : 83/1000≤ W (1/(4*z^2)) := by
  have lo := W_first_mode (x:=1/(4*z^2)) (by positivity)
  have r : 9 ≤ 4*π^2*(1/(4*z^2)) := by
    rw [show 4*π^2*(1/(4*z^2))=π^2/z^2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos zp)).mpr
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤3) pi_gt_three,pow_le_pow_left₀ zp.le zu 2]
  have e : (512:ℝ)≤exp (9:ℝ) := by
    have one : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    simpa only [show (2:ℝ)^9=512 by norm_num,← exp_nat_mul, Nat.cast_ofNat, mul_one] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) one 9
  have upper := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<512) (e.trans (exp_le_exp.mpr r)))
  have id : -4*π^2*(1/(4*z^2))=-(4*π^2*(1/(4*z^2))) := by ring
  rw [id,exp_neg,←one_div] at lo
  linarith only [upper,lo]

private theorem B_anchor {z k q : ℝ} (zp : 0<z) (bound : q≤W (1/(4*z^2)))
    (factor : k^2≤1+4*z^2*q) : k*c≤B z := by
  let f := fun t : ℝ => k * Real.sqrt (v t)
  have fi : IntervalIntegrable f volume 0 1 := (by unfold f v; fun_prop : Continuous f).intervalIntegrable _ _
  have lower := intervalIntegral.integral_mono_on (zero_le_one' ℝ) fi (scaled_integrable zp)
    (fun t ht => show f t ≤ scaled z t from by
      rw [scaled_eq zp]
      have vv : 0 ≤ v t := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
      have mx : 4*v t ≤ 1 := by unfold v; nlinarith [sq_nonneg (2*t-1)]
      have hs := W_scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) vv) mx (by positivity : 0 ≤ 1/(4*z^2))
      have alg : 4*v t*(1/(4*z^2)) = 1/z^2*v t := by ring
      rw [alg] at hs
      have inequality := (mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) vv)).trans hs
      apply Real.le_sqrt_of_sq_le
      simp only [f,mul_pow,Real.sq_sqrt vv]
      nlinarith only [mul_le_mul_of_nonneg_left inequality (sq_nonneg z),
        mul_le_mul_of_nonneg_right factor vv])
  dsimp [f] at lower
  rw [intervalIntegral.integral_const_mul,integral_sqrt_v] at lower
  unfold scaled at lower
  rw [intervalIntegral.integral_const_mul] at lower
  unfold B L
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  change _ ≤ z * _
  apply le_trans _ lower
  unfold c
  nlinarith only [congrArg (fun x:ℝ => k*x) (Real.sq_sqrt Real.pi_pos.le)]


private theorem B_column {l z T : ℝ} (lp : 0<l) (lz : l≤z) (lu : l≤1)
    (Tp : 0≤T) (factor : (T/c0)^2≤1+4*l^2*(83/1000)) : T≤B z := by
  have c0p : 0<c0 := by norm_num [c0]
  have anchor := B_anchor lp (W_anchor lp lu) factor
  have ratio : 0≤T/c0 := div_nonneg Tp c0p.le
  have lower := mul_le_mul_of_nonneg_left c_lower.le ratio
  change T/c0*c0≤T/c0*c at lower
  rw [div_mul_cancel₀ _ c0p.ne'] at lower
  exact (lower.trans anchor).trans (B_monotone lp (lp.trans_le lz) lz)

/-- The five columns printed in Appendix G, including both endpoints of each
adjacent closed interval. -/
theorem paper_five_columns_from_bounds (Q : QuadratureBounds) {z : ℝ} (zp : 0<z) :
    (z≤1/2 → 7425/10000≤H z ∧ 22155/100000≤B z) ∧
    (1/2≤z → z≤3/4 → 6587/10000≤H z ∧ 2305/10000≤B z) ∧
    (3/4≤z → z≤7/8 → 6376/10000≤H z ∧ 24135/100000≤B z) ∧
    (7/8≤z → z≤1 → 62438/100000≤H z ∧ 2481/10000≤B z) ∧
    (1≤z → 6082/10000≤H z ∧ 2557/10000≤B z) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro zu
    exact ⟨H_column Q zp zu (by norm_num) (by norm_num [j]) (by norm_num [j,c0]) (by norm_num [j]),
      (show (22155:ℝ)/100000≤c by linarith only [c_lower]).trans (c_le_B zp)⟩
  · intro l u
    exact ⟨H_column Q zp u (by norm_num) (by norm_num [j]) (by norm_num [j,c0]) (by norm_num [j]),
      B_column (by norm_num) l (by norm_num) (by norm_num) (by norm_num [c0])⟩
  · intro l u
    exact ⟨H_column Q zp u (by norm_num) (by norm_num [j]) (by norm_num [j,c0]) (by norm_num [j]),
      B_column (by norm_num) l (by norm_num) (by norm_num) (by norm_num [c0])⟩
  · intro l u
    exact ⟨H_column Q zp u (by norm_num) (by norm_num [j]) (by norm_num [j,c0]) (by norm_num [j]),
      B_column (by norm_num) l (by norm_num) (by norm_num) (by norm_num [c0])⟩
  · intro l
    exact ⟨(show (6082:ℝ)/10000≤H z by linarith only [H_lower Q zp]),
      B_column (by norm_num) l (by norm_num) (by norm_num) (by norm_num [c0])⟩

theorem paper_five_columns {z : ℝ} (zp : 0<z) :
    (z≤1/2 → 7425/10000≤H z ∧ 22155/100000≤B z) ∧
    (1/2≤z → z≤3/4 → 6587/10000≤H z ∧ 2305/10000≤B z) ∧
    (3/4≤z → z≤7/8 → 6376/10000≤H z ∧ 24135/100000≤B z) ∧
    (7/8≤z → z≤1 → 62438/100000≤H z ∧ 2481/10000≤B z) ∧
    (1≤z → 6082/10000≤H z ∧ 2557/10000≤B z) := paper_five_columns_from_bounds verifiedQuadratureBounds zp

private theorem strict_cell {d : ℕ} {z h b : ℝ} (hd : 3 ≤ d) (hh : h ≤ H z) (hb : b ≤ B z)
    (bpos : 0 ≤ b) (slope : 646/1000 ≤ (3464/1000)*b)
    (atThree : (646/1000)*(173206/100000) ≤ h+2*b) :
    (646:ℝ)/1000 < reduced d z := by
  have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
  have dp : 0 < (d:ℝ) := by linarith
  let s := Real.sqrt (d:ℝ)
  let u := Real.sqrt 3
  have ss : s^2 = d := Real.sq_sqrt dp.le
  have us : u^2 = 3 := Real.sq_sqrt (by norm_num)
  have usl : (1732:ℝ)/1000 ≤ u := Real.le_sqrt_of_sq_le (by norm_num)
  have usu : u < (173206:ℝ)/100000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have su : u ≤ s := Real.sqrt_le_sqrt dr
  have coef : 0 ≤ b*(s+u)-646/1000 := by linarith [mul_le_mul_of_nonneg_left (show 3464/1000 ≤ s+u by linarith) bpos]
  have inc := mul_nonneg (sub_nonneg.mpr su) coef
  have cb := mul_le_mul_of_nonneg_left hb (show 0 ≤ (d:ℝ)-1 by linarith)
  unfold reduced
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr dp)]
  change _ * s < _
  nlinarith only [hh,cb,inc,atThree,usu,congrArg (fun x:ℝ => b*x) ss,
    congrArg (fun x:ℝ => b*x) us]


/-- The paper's strict floor for every attaining or nonattaining shape. -/
theorem strict_floor_from_bounds (Q : QuadratureBounds) {d : ℕ} (hd : 3≤d) {z : ℝ} (zp : 0<z) :
    (646:ℝ)/1000 < reduced d z := by
  obtain ⟨one,two,three,four,five⟩ := paper_five_columns_from_bounds Q zp
  by_cases a : z≤1/2
  · obtain ⟨h,b⟩ := one a; apply strict_cell hd h b <;> norm_num
  by_cases b : z≤3/4
  · obtain ⟨h,g⟩ := two (le_of_not_ge a) b; apply strict_cell hd h g <;> norm_num
  by_cases c : z≤7/8
  · obtain ⟨h,g⟩ := three (le_of_not_ge b) c; apply strict_cell hd h g <;> norm_num
  by_cases e : z≤1
  · obtain ⟨h,g⟩ := four (le_of_not_ge c) e; apply strict_cell hd h g <;> norm_num
  obtain ⟨h,g⟩ := five (le_of_not_ge e); apply strict_cell hd h g <;> norm_num

theorem strict_floor {d : ℕ} (hd : 3≤d) {z : ℝ} (zp : 0<z) :
    (646:ℝ)/1000 < reduced d z := strict_floor_from_bounds verifiedQuadratureBounds hd zp

theorem witness_gap : ∃ a b : ℝ, 0<a ∧ 0<b ∧ shape 1 a b=291/200 ∧
    K 1 a b-kappa<(5332406:ℝ)/100000000000 := by
  obtain ⟨a,b,ha,hb,hz,upper⟩ := K_witness_upper
  exact ⟨a,b,ha,hb,hz,by linarith only [verified_kappa_precise.1,upper]⟩

/-- The explicit balanced witness printed below the rational tangent certificate. -/
theorem explicit_witness_from_bounds
    (hi : H (291/200) < (60827485406:ℝ)/100000000000) (lo : (60822153:ℝ)/100000000≤kappa) :
    let z : ℝ := 291/200
    let a := (1/2)*sqrt (z/c)
    let b := z/sqrt a
    0<a ∧ 0<b ∧ shape 1 a b=z ∧ K 1 a b=H z ∧
      K 1 a b-kappa<(5332406:ℝ)/100000000000 := by
  let z : ℝ := 291/200
  let a := (1/2)*sqrt (z/c)
  let b := z/sqrt a
  have zp : 0<z := by norm_num [z]
  have ap : 0<a := by dsimp [a];positivity [c_pos]
  have bp : 0<b := by dsimp [b];positivity
  have hz : shape 1 a b=z := by simp [shape,b,(sqrt_pos.mpr ap).ne']
  have prod : sqrt (z/c)*sqrt (c/z)=1 := by
    rw [←sqrt_mul (div_nonneg zp.le c_pos.le),show z/c*(c/z)=1 by field_simp [c_pos.ne'],sqrt_one]
  have one : 2*a*sqrt (c/z)=1 := by dsimp [a];linarith only [prod]
  have penalty := fixed_shape_scale_penalty (d:=1) (by decide) ap bp hz
  change K 1 a b - reduced 1 z = sqrt (c/((1:ℝ)*z))/2*((2*a*sqrt (c/((1:ℝ)*z))-1)^2/(2*a*sqrt (c/((1:ℝ)*z)))) at penalty
  rw [one_mul,one,reduced_one] at penalty
  norm_num at penalty
  have eq : K 1 a b=H z := by linarith only [penalty]
  exact ⟨ap,bp,hz,eq,by rw [eq];linarith only [hi,lo]⟩

theorem explicit_witness :
    let z : ℝ := 291/200
    let a := (1/2)*sqrt (z/c)
    let b := z/sqrt a
    0<a ∧ 0<b ∧ shape 1 a b=z ∧ K 1 a b=H z ∧
      K 1 a b-kappa<(5332406:ℝ)/100000000000 := explicit_witness_from_bounds H_witness_upper verified_kappa_precise.1

end Shellsort.F09.LargerDivisor
end
