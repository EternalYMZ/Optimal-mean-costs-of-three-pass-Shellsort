import P01Proofs.PreliminaryPasses

noncomputable section
open Filter Real
open scoped Topology
namespace Shellsort.F09.Rate

/-- Dividing the finite rounding error by its noncritical second-pass scale. -/
theorem normalized_second_rounding {n h g : ℕ} (hn : 0<n) (hh : 0<h) (hg : 0<g)
    (C : ℝ) (bound : |C-(n:ℝ)*((h:ℝ)-1)*F09Second.integratedDifference (n/h)/(2*g)|
      ≤ 4*n*((g:ℝ)+(h:ℝ)/g)) :
    |C*g/(n*sqrt ((n:ℝ)*h))-sqrt π/8| ≤
      4*(g:ℝ)^2/sqrt ((n:ℝ)*h)+5*sqrt ((h:ℝ)/n)+(sqrt π/8)/(h:ℝ) := by
  let s := sqrt ((n:ℝ)*h)
  let c := sqrt π/8
  let P := F09Second.integratedDifference (n/h)/2
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  have gr : (0:ℝ)<g := by exact_mod_cast hg
  have h1 : (1:ℝ)≤h := by exact_mod_cast hh
  have sp : 0<s := by dsimp [s]; positivity
  have cp : 0≤c := by dsimp [c]; positivity
  have sh : s/h = sqrt n/sqrt h := by
    dsimp [s]; rw [sqrt_mul nr.le]
    have a := sq_sqrt hr.le
    field_simp; nlinarith only [a]
  have hs : (h:ℝ)/s = sqrt ((h:ℝ)/n) := by
    dsimp [s]; rw [sqrt_mul nr.le,sqrt_div hr.le]
    field_simp; nlinarith only [sq_sqrt hr.le]
  have cb : c≤1/2 := by
    have aux := sqrt_le_sqrt pi_lt_four.le
    norm_num at aux
    dsimp [c]; linarith
  have f := sqrt_source_length (n:=n) hh
  have w := FourPass.integrated_error (n/h)
  have approx : |P-c*(s/h)|≤1 := by
    dsimp only [P,c]; dsimp only [c] at cp cb; rw [sh,abs_le]
    constructor <;> linarith only [w.1,w.2,mul_le_mul_of_nonneg_left f.1 cp,
      mul_le_mul_of_nonneg_left f.2 cp,cb]
  have pos : 0≤(g:ℝ)/(n*s) := by positivity
  have scale : |C*g/(n*s)-((h:ℝ)-1)/s*P| ≤ 4*((g:ℝ)^2/s+h/s) := by
    calc
      _ = |C-(n:ℝ)*((h:ℝ)-1)*F09Second.integratedDifference (n/h)/(2*g)| *
            ((g:ℝ)/(n*s)) := by
        rw [← abs_of_nonneg pos,← abs_mul]
        congr 1; dsimp only [P]; field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right bound pos).trans (le_of_eq (by field_simp))
  have hp : 0≤((h:ℝ)-1)/s := by positivity
  have shape : |((h:ℝ)-1)/s*P-c| ≤ h/s+c/h := by
    calc
      _ = |((h:ℝ)-1)/s*(P-c*(s/h)) - c/h| := by congr 1; field_simp; ring
      _ ≤ |((h:ℝ)-1)/s*(P-c*(s/h))| + |c/h| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg hp,abs_of_nonneg (div_nonneg cp hr.le)]
        have z := mul_le_mul_of_nonneg_left approx hp
        have l := div_le_div_of_nonneg_right (show (h:ℝ)-1≤h by linarith) sp.le
        linarith
  change |C*g/(n*s)-c| ≤ _
  have tri := abs_sub_le (C*g/(n*s)) (((h:ℝ)-1)/s*P) c
  change |C*g/(n*s)-c| ≤ 4*(g:ℝ)^2/s+5*sqrt ((h:ℝ)/n)+c/h
  rw [← hs, show 4*(g:ℝ)^2/s=4*((g:ℝ)^2/s) by ring]; linarith only [tri,scale,shape]

/-- The three size conditions in the manuscript suffice even when the gap ratio stays bounded. -/
theorem second_rounding_limit_of_bound (N h g : ℕ → ℕ) (C : ℕ → ℝ)
    (np : ∀ k, 0<N k) (hp : ∀ k, 0<h k) (gp : ∀ k, 0<g k)
    (growth : Tendsto h atTop atTop)
    (short : Tendsto (fun k => (h k:ℝ)/N k) atTop (𝓝 0))
    (gaps : Tendsto (fun k => (g k:ℝ)^2/sqrt ((N k:ℝ)*h k)) atTop (𝓝 0))
    (bound : ∀ k, |C k-(N k:ℝ)*((h k:ℝ)-1)*F09Second.integratedDifference (N k/h k)/(2*g k)|
      ≤ 4*N k*((g k:ℝ)+(h k:ℝ)/g k)) :
    Tendsto (fun k => C k*g k/(N k*sqrt ((N k:ℝ)*h k))) atTop (𝓝 (sqrt π/8)) := by
  have small : Tendsto (fun k => sqrt ((h k:ℝ)/N k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (continuous_sqrt.tendsto 0).comp short
  have inv : Tendsto (fun k => (sqrt π/8)/(h k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp growth)
  have err := ((gaps.const_mul (4:ℝ)).add (small.const_mul 5)).add inv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by simpa only [mul_zero,add_zero] using err)
  intro k
  rw [Real.norm_eq_abs]
  simpa only [mul_div_assoc] using normalized_second_rounding (np k) (hp k) (gp k) (C k) (bound k)

end Shellsort.F09.Rate
end
