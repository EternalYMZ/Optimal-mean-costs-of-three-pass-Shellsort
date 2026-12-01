import P01Proofs.SignedCritical

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- The unnormalized positive discrepancy is simultaneously of order n^(3/2)
and g^3 h^(3/2), with both multipliers uniform on the chosen shape rectangle. -/
theorem signed_critical_order {n h g : ℕ} (np : 0<n) (hp : 0<h) (gp : 0<g) (hc : h.Coprime g)
    {u a b c e l M : ℝ} (u1 : 1≤u) (ap : 0<a) (cp : 0<c) (lp : 0<l)
    (size : (n:ℝ)=u^4) (gl : a*u≤g) (gu : (g:ℝ)≤b*u) (hl : c*u^2≤h) (hu : (h:ℝ)≤e*u^2)
    (clk : l≤((n/h:ℕ):ℝ)/g^2) (upper : ((n/h:ℕ):ℝ)/g^2≤M) (large : 2*signedCoefficient a b c l≤u*heatGap M) :
    let X := (n:ℝ)*JK.psi h g-lastMean n h g
    let A := heatGap M/2
    let B := Jinf+signedCoefficient a b c l
    0<X ∧ (A*a*sqrt c)*((n:ℝ)*sqrt n)≤X ∧ X≤(B*b*sqrt e)*((n:ℝ)*sqrt n) ∧
      A*l*((g:ℝ)^3*h*sqrt h)≤X ∧ X≤B*(M+1)*((g:ℝ)^3*h*sqrt h) := by
  let X := (n:ℝ)*JK.psi h g-lastMean n h g
  let A := heatGap M/2
  let B := Jinf+signedCoefficient a b c l
  let W := (n:ℝ)*g*sqrt h
  have N : (0:ℝ)<n := by exact_mod_cast np
  have H : (0:ℝ)<h := by exact_mod_cast hp
  have G : (0:ℝ)<g := by exact_mod_cast gp
  have up := zero_lt_one.trans_le u1
  have wp : 0<W := by dsimp [W];positivity
  obtain ⟨p,lo,hi⟩ := signed_critical_positive np hp gp hc u1 ap cp lp gl gu hl clk upper large
  change 0<A at p;change A≤X/W at lo;change X/W≤B at hi
  have x0 : 0<X := (mul_pos p wp).trans_le ((le_div_iff₀ wp).mp lo)
  have b0 : 0≤B := (p.le.trans lo).trans hi
  have bpos : 0<b := by by_contra! hn;exact (not_le_of_gt G) (gu.trans (mul_nonpos_of_nonpos_of_nonneg hn up.le))
  have epos : 0<e := by by_contra! hn;exact (not_le_of_gt H) (hu.trans (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg u)))
  have q : sqrt (n:ℝ)=u^2 := by rw [size,show u^4=(u^2)^2 by ring,sqrt_sq (sq_nonneg u)]
  have shl := sqrt_le_sqrt hl
  have shu := sqrt_le_sqrt hu
  rw [sqrt_mul cp.le,sqrt_sq up.le] at shl
  rw [sqrt_mul epos.le,sqrt_sq up.le] at shu
  have Wlo : (a*sqrt c)*((n:ℝ)*sqrt n)≤W := by
    rw [q]; dsimp [W]
    have z := mul_le_mul gl shl (mul_nonneg (sqrt_nonneg _) up.le) G.le
    nlinarith only [mul_le_mul_of_nonneg_left z N.le]
  have Whi : W≤(b*sqrt e)*((n:ℝ)*sqrt n) := by
    rw [q];dsimp [W]
    have z := mul_le_mul gu shu (sqrt_nonneg _) (mul_nonneg bpos.le up.le)
    nlinarith only [mul_le_mul_of_nonneg_left z N.le]
  have floor := floor_heat_clock (n:=n) hp gp
  have diff := floor.2.2
  have g1 : (1:ℝ)≤g := by exact_mod_cast gp
  have g2 : 1≤(g:ℝ)^2 := by nlinarith only [sq_nonneg ((g:ℝ)-1),g1]
  have dg := (div_le_one (sq_pos_of_pos G)).mpr g2
  have ll : l≤(n:ℝ)/h/g^2 := clk.trans floor.1
  have hh : (n:ℝ)/h/g^2≤M+1 := by linarith only [diff,dg,upper]
  rw [div_div] at ll hh
  have Wlo2 := (le_div_iff₀ (mul_pos H (sq_pos_of_pos G))).mp ll
  have Whi2 := (div_le_iff₀ (mul_pos H (sq_pos_of_pos G))).mp hh
  have slo := mul_le_mul_of_nonneg_right Wlo2 (mul_nonneg G.le (sqrt_nonneg (h:ℝ)))
  have shi := mul_le_mul_of_nonneg_right Whi2 (mul_nonneg G.le (sqrt_nonneg (h:ℝ)))
  have xl := (le_div_iff₀ wp).mp lo
  have xh := (div_le_iff₀ wp).mp hi
  change 0<X ∧ (A*a*sqrt c)*((n:ℝ)*sqrt n)≤X ∧ X≤(B*b*sqrt e)*((n:ℝ)*sqrt n) ∧
    A*l*((g:ℝ)^3*h*sqrt h)≤X ∧ X≤B*(M+1)*((g:ℝ)^3*h*sqrt h)
  refine ⟨x0,?_,?_,?_,?_⟩
  · apply le_trans _ xl; linarith only [mul_le_mul_of_nonneg_left Wlo p.le]
  · apply xh.trans; linarith only [mul_le_mul_of_nonneg_left Whi b0]
  · apply le_trans _ xl; dsimp [W]; nlinarith only [mul_le_mul_of_nonneg_left slo p.le]
  · apply xh.trans; dsimp [W];nlinarith only [mul_le_mul_of_nonneg_left shi b0]

end Shellsort.F09.Rate
end
