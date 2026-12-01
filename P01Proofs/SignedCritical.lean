import P01Proofs.HeatGap
import P01Proofs.FinalWindow

noncomputable section
namespace Shellsort.F09.Rate
open Real

def lastMean (n h g : ℕ) := uniformAverage (fun p : RankPlacement n =>
  (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))

def signedCoefficient (a b c l : ℝ) :=
  2/sqrt c + sqrt (2/π)/(2*a) +
    (2*((4+2*Stein.errorConstant)/sqrt c+
      (4*sqrt (2/π)/sqrt (heatFloor l))*arcCoefficient*(1/a+b/c)) + 1/(sqrt (2*π)*a))

def heatGap (M : ℝ) := exp (-π^2*M)/(π^2*sqrt (2*π))

/-- The signed estimate for the actual last pass and original binomial function.
The integer heat clock and the finite threshold/shape assumptions are explicit. -/
theorem signed_critical_error {n h g : ℕ} (np : 0<n) (hp : 0<h) (gp : 0<g) (hc : h.Coprime g)
    {u a b c l : ℝ} (up : 0<u) (ap : 0<a) (cp : 0<c) (lp : 0<l)
    (gl : a*u≤g) (gu : (g:ℝ)≤b*u) (hl : c*u^2≤h) (clk : l≤((n/h:ℕ):ℝ)/g^2) :
    let lam := ((n/h:ℕ):ℝ)/g^2
    |((n:ℝ)*JK.psi h g-lastMean n h g)/((n:ℝ)*g*sqrt h)-(Jinf-J lam)|≤signedCoefficient a b c l/u := by
  let lam := ((n/h:ℕ):ℝ)/g^2
  let k := sqrt (2/π)
  let E := arcError g h
  have N : 0<(n:ℝ) := by exact_mod_cast np
  have H : 0<(h:ℝ) := by exact_mod_cast hp
  have G : 0<(g:ℝ) := by exact_mod_cast gp
  have sg := one_div_le_one_div_of_le (mul_pos ap up) gl
  have hrow := sqrt_le_sqrt hl
  rw [sqrt_mul cp.le,sqrt_sq up.le] at hrow
  have sh := one_div_le_one_div_of_le (mul_pos (sqrt_pos.mpr cp) up) hrow
  have shape := shape_scale up ap cp gl gu hl
  have coefficient : 0≤arcCoefficient := by unfold arcCoefficient;positivity
  have ar : E≤arcCoefficient*((1/a+b/c)/u) := (arc_error_window gp hp).trans (mul_le_mul_of_nonneg_left shape coefficient)
  have ref := psi_rate hp gp
  have cost := coprime_last_error np hp gp hc lp clk
  have z := abs_sub_le (JK.psi h g/((g:ℝ)*sqrt h)-Jinf) 0
    (lastMean n h g/((n:ℝ)*g*sqrt h)-J lam)
  rw [sub_zero,zero_sub,abs_neg] at z
  have eq : ((n:ℝ)*JK.psi h g-lastMean n h g)/((n:ℝ)*g*sqrt h)-(Jinf-J lam) =
      (JK.psi h g/((g:ℝ)*sqrt h)-Jinf)-(lastMean n h g/((n:ℝ)*g*sqrt h)-J lam) := by field_simp;ring
  change |_-(Jinf-J lam)|≤_
  rw [eq]
  apply (z.trans (add_le_add ref cost)).trans
  let p := 4+2*Stein.errorConstant
  let r := 4*k/sqrt (heatFloor l)
  have p0 : 0≤p := by dsimp [p];positivity [Stein.errorConstant_nonneg]
  have r0 : 0≤r := by dsimp [r,k];positivity
  have e1 := mul_le_mul_of_nonneg_left sh (by norm_num : (0:ℝ)≤2)
  have e2 := mul_le_mul_of_nonneg_left sg (by positivity : 0≤k/2)
  have e3 := mul_le_mul_of_nonneg_left sh p0
  have e4 := mul_le_mul_of_nonneg_left ar r0
  have e5 := mul_le_mul_of_nonneg_left sg (by positivity : 0≤1/sqrt (2*π))
  change (2/sqrt h + k/(2*g))+(2*(p/sqrt h+k*4*E/sqrt (heatFloor l))+1/(sqrt (2*π)*g))≤_
  calc
    _ = 2*(1/sqrt h)+(k/2)*(1/(g:ℝ))+(2*(p*(1/sqrt h)+r*E)+(1/sqrt (2*π))*(1/(g:ℝ))) := by dsimp [r];ring
    _ ≤ _ := (add_le_add (add_le_add e1 e2) (add_le_add (mul_le_mul_of_nonneg_left (add_le_add e3 e4) (by norm_num : 0≤(2:ℝ))) e5)).trans_eq (by dsimp [signedCoefficient,r,p,k];ring)

/-- The sign and both sides of the order estimate hold beyond the explicit
threshold. With u=n^(1/4) it is a uniform eventual estimate on any shape box. -/
theorem signed_critical_positive {n h g : ℕ} (np : 0<n) (hp : 0<h) (gp : 0<g) (hc : h.Coprime g)
    {u a b c l M : ℝ} (u1 : 1≤u) (ap : 0<a) (cp : 0<c) (lp : 0<l)
    (gl : a*u≤g) (gu : (g:ℝ)≤b*u) (hl : c*u^2≤h) (clk : l≤((n/h:ℕ):ℝ)/g^2)
    (upper : ((n/h:ℕ):ℝ)/g^2≤M) (large : 2*signedCoefficient a b c l≤u*heatGap M) :
    let Z := ((n:ℝ)*JK.psi h g-lastMean n h g)/((n:ℝ)*g*sqrt h)
    0<heatGap M/2 ∧ heatGap M/2≤Z ∧ Z≤Jinf+signedCoefficient a b c l := by
  let lam := ((n/h:ℕ):ℝ)/g^2
  let Z := ((n:ℝ)*JK.psi h g-lastMean n h g)/((n:ℝ)*g*sqrt h)
  let C := signedCoefficient a b c l
  have up := zero_lt_one.trans_le u1
  have b0 : 0≤b := by by_contra! bad; have gg := (by exact_mod_cast gp : (0:ℝ)<g);exact (not_le_of_gt gg) (gu.trans (mul_nonpos_of_nonpos_of_nonneg bad.le up.le))
  have ka : 0≤arcCoefficient := by unfold arcCoefficient;positivity
  have cn : 0≤C := by dsimp [C,signedCoefficient];positivity [Stein.errorConstant_nonneg]
  have rate := signed_critical_error np hp gp hc up ap cp lp gl gu hl clk
  change |Z-(Jinf-J lam)|≤C/u at rate
  have gap : heatGap M≤Jinf-J lam := heat_gap (lp.le.trans clk) upper
  have p : 0<heatGap M := by dsimp [heatGap];positivity
  have le : C/u≤heatGap M/2 := (div_le_iff₀ up).mpr (by linarith only [large])
  have self := div_le_self cn u1
  exact ⟨half_pos p,by linarith only [gap,(abs_le.mp rate).1,le],by linarith only [J_nonneg lam,(abs_le.mp rate).2,self]⟩

end Shellsort.F09.Rate
end
