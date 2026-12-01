import P01Proofs.ClockTransfer

noncomputable section
namespace Shellsort.F09.Rate
open Real

def recoveryCoefficient (d : ℕ) (a b e f : ℝ) :=
  let lam := (d:ℝ)^2/(a*b^2)
  c*e/(b*sqrt a)+(((b+f)*e/sqrt a+f*sqrt a)/(d*sqrt d))*(J lam+((d:ℝ)-1)*L lam)

/-- Moving both normalized gaps upward by e/u,f/u incurs a one-sided
O(1/u) change in the true coefficient, uniformly over the selected gaps. -/
theorem K_upper_recovery {d : ℕ} (dp : 0<d) {a b e f A B u : ℝ} (ap : 0<a) (bp : 0<b)
    (u1 : 1≤u) (al : a≤A) (au : A≤a+e/u) (bl : b≤B) (bu : B≤b+f/u) :
    K d A B ≤ K d a b+recoveryCoefficient d a b e f/u := by
  have up : 0<u := zero_lt_one.trans_le u1
  have A0 := ap.trans_le al
  have B0 := bp.trans_le bl
  have dpos : (0:ℝ)<d := by exact_mod_cast dp
  have d1 : 0≤(d:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast dp)
  have e0 : 0≤e := by
    by_contra! neg
    have := div_neg_of_neg_of_pos neg up
    linarith
  have f0 : 0≤f := by
    by_contra! neg
    have := div_neg_of_neg_of_pos neg up
    linarith
  let s := sqrt a
  have sp : 0<s := sqrt_pos.mpr ap
  have sq : s^2=a := sq_sqrt ap.le
  have su : s≤sqrt A := sqrt_le_sqrt al
  have rt : sqrt A≤s+(e/s)/u := by
    have ee : sqrt A-s≤e/u/s := by
      apply (le_div_iff₀ sp).mpr
      nlinarith only [sq,sq_sqrt A0.le,au,sq_nonneg (sqrt A-s),mul_nonneg (sub_nonneg.mpr su) sp.le]
    calc
      _ ≤ s+e/u/s := by linarith only [ee]
      _ = _ := by ring
  let D := (d:ℝ)*sqrt d
  let x := (d:ℝ)^2/(a*b^2)
  let y := (d:ℝ)^2/(A*B^2)
  let F := fun z => J z+((d:ℝ)-1)*L z
  have dd : 0<D := by dsimp [D];positivity
  have y0 : 0≤y := by dsimp [y];positivity
  have yx : y≤x := div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos ap (sq_pos_of_pos bp))
    (mul_le_mul al (pow_le_pow_left₀ bp.le bl 2) (sq_nonneg b) A0.le)
  have mono := profiles_increasing y0 yx
  have fm : F y≤F x := add_le_add mono.1 (mul_le_mul_of_nonneg_left mono.2 d1)
  have Fx0 : 0≤F x := by
    dsimp [F]
    apply add_nonneg (J_nonneg _)
    apply mul_nonneg d1
    unfold L
    exact div_nonneg (intervalIntegral.integral_nonneg_of_forall zero_le_one (fun t => sqrt_nonneg _)) (sqrt_nonneg _)
  have first : 1/(4*A)≤1/(4*a) := one_div_le_one_div_of_le (by positivity) (by linarith only [al])
  have second : c*sqrt A/B≤c*s/b+(c*e/(b*s))/u := by
    have divS := div_le_div₀ (mul_nonneg c_pos.le (add_nonneg sp.le (by positivity))) (mul_le_mul_of_nonneg_left rt c_pos.le) bp bl
    exact divS.trans_eq (by ring)
  have Blim : B≤b+f := bu.trans (add_le_add le_rfl (div_le_self f0 u1))
  let E := (b+f)*e/s+f*s
  have coeff : B*sqrt A≤b*s+E/u := by
    calc
      _ ≤ B*(s+(e/s)/u) := mul_le_mul_of_nonneg_left rt B0.le
      _ = B*s+B*((e/s)/u) := by ring
      _ ≤ (b+f/u)*s+(b+f)*((e/s)/u) := add_le_add (mul_le_mul_of_nonneg_right bu sp.le)
        (mul_le_mul_of_nonneg_right Blim (by positivity))
      _ = _ := by dsimp [E];ring
  have last : B*sqrt A/D*F y ≤ b*s/D*F x+(E/D*F x)/u := by
    calc
      _ ≤ B*sqrt A/D*F x := mul_le_mul_of_nonneg_left fm (by positivity)
      _ ≤ ((b*s+E/u)/D)*F x := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right coeff dd.le) Fx0
      _ = _ := by ring
  change 1/(4*A)+c*sqrt A/B+B*sqrt A/D*F y≤1/(4*a)+c*s/b+b*s/D*F x+_
  unfold recoveryCoefficient
  change _≤1/(4*a)+c*s/b+b*s/D*F x+(c*e/(b*s)+E/D*F x)/u
  rw [add_div]
  linarith only [first,second,last]

end Shellsort.F09.Rate
end
