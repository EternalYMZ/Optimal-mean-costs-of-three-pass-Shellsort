import P01Proofs.SignedOrder
import P01Proofs.ShapeClock

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- Uniform version of Corollary cor:jk-sign. A single cutoff and three positive
constants work simultaneously for every legal coprime table in the rectangle. -/
theorem signed_rectangle {U : ℝ} (U1 : 1≤U) :
    ∃ E>0, ∃ b>0, ∃ B>0, ∃ N : ℕ, ∀ n≥N, ∀ h g : ℕ,
      h<n → g<h → 2≤g → h.Coprime g →
      (h:ℝ)/sqrt n∈Set.Icc (1/U) U → (g:ℝ)/sqrt (sqrt n)∈Set.Icc (1/U) U →
      let u := sqrt (sqrt (n:ℝ))
      let lam := ((n/h:ℕ):ℝ)/g^2
      let X := (n:ℝ)*JK.psi h g-lastMean n h g
      |X/((n:ℝ)*g*sqrt h)-(Jinf-J lam)|≤E/u ∧ 0<X ∧
        b*((n:ℝ)*sqrt n)≤X ∧ X≤B*((n:ℝ)*sqrt n) ∧
        b*((g:ℝ)^3*h*sqrt h)≤X ∧ X≤B*((g:ℝ)^3*h*sqrt h) := by
  let a := 1/U
  let l := 1/(2*U^3)
  let M := U^3+1
  let C := signedCoefficient a U a l
  let A := heatGap M/2
  let D := Jinf+C
  let b := min (A*a*sqrt a) (A*l)
  let B := 1+|D*U*sqrt U|+|D*(M+1)|
  have Up : 0<U := zero_lt_one.trans_le U1
  have ap : 0<a := by dsimp [a]; positivity
  have lp : 0<l := by dsimp [l]; positivity
  have heat : 0<heatGap M := by unfold heatGap; positivity
  have Ap : 0<A := by dsimp [A]; positivity
  have bp : 0<b := lt_min (by positivity) (by positivity)
  have Bp : 0<B := by dsimp [B]; positivity
  let cutoff := max 1 (2*C/heatGap M)
  obtain ⟨N,big⟩ := exists_nat_ge (cutoff^4)
  refine ⟨1+|C|,by positivity,b,bp,B,Bp,N,?_⟩
  intro n nN h g hn gh g2 hc hbox gbox
  let u := sqrt (sqrt (n:ℝ))
  have hp : 0<h := by omega
  have gp : 0<g := by omega
  have np : 0<n := by omega
  have nr : 0<(n:ℝ) := by exact_mod_cast np
  have up : 0<u := sqrt_pos.mpr (sqrt_pos.mpr nr)
  have size : (n:ℝ)=u^4 := by
    rw [show u^4=(u^2)^2 by ring,show u^2=sqrt n from sq_sqrt (sqrt_nonneg _),sq_sqrt nr.le]
  have lhs : cutoff≤u := le_of_pow_le_pow_left₀ (by norm_num : 4≠0) up.le (by rw [←size];exact big.trans (by exact_mod_cast nN))
  have u1 : 1≤u := (le_max_left ..).trans lhs
  have cutoffok : 2*C ≤ u*heatGap M := (div_le_iff₀ heat).mp ((le_max_right ..).trans lhs)
  let H := (h:ℝ)/sqrt n
  let G := (g:ℝ)/u
  have h1 : a≤H := hbox.1
  have g1 : a≤G := gbox.1
  have he : ((1*h:ℕ):ℝ)=H*sqrt n := by simp [H,ne_of_gt (sqrt_pos.mpr nr)]
  have ge : ((1*g:ℕ):ℝ)=G*sqrt (sqrt n) := by change _=G*u; simp [G,up.ne']
  have clk := rectangle_clock (n:=n) (d:=1) (by decide) hp gp (by simpa using hn.le)
    (ap.trans_le h1) (ap.trans_le g1) U1 ((div_le_iff₀ Up).mp h1)
    ((div_le_iff₀ Up).mp g1) hbox.2 gbox.2 he ge
  norm_num only [one_mul,Nat.cast_one,one_pow] at clk
  have lo : l≤((n/h:ℕ):ℝ)/g^2 := clk.1
  have hi : ((n/h:ℕ):ℝ)/g^2≤M := (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_add_right (n/h) 1)) (sq_nonneg (g:ℝ))).trans clk.2
  have gl : a*u≤g := (le_div_iff₀ up).mp g1
  have gu : (g:ℝ)≤U*u := (div_le_iff₀ up).mp gbox.2
  have ss : u^2=sqrt n := sq_sqrt (sqrt_nonneg _)
  have hl : a*u^2≤h := by rw [ss]; exact (le_div_iff₀ (sqrt_pos.mpr nr)).mp h1
  have hu : (h:ℝ)≤U*u^2 := by rw [ss]; exact (div_le_iff₀ (sqrt_pos.mpr nr)).mp hbox.2
  have err := signed_critical_error np hp gp hc up ap ap lp gl gu hl lo
  obtain ⟨sgn,bl,br,cl,cr⟩ := signed_critical_order np hp gp hc u1 ap ap lp size gl gu hl hu lo hi cutoffok
  have ce : C≤1+|C| := by linarith only [le_abs_self C]
  have B1 : D*U*sqrt U≤B := by dsimp only [B];linarith only [le_abs_self (D*U*sqrt U),abs_nonneg (D*(M+1))]
  have B2 : D*(M+1)≤B := by dsimp only [B];linarith only [le_abs_self (D*(M+1)),abs_nonneg (D*U*sqrt U)]
  exact ⟨err.trans (div_le_div_of_nonneg_right ce up.le),sgn,
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans bl,
    br.trans (mul_le_mul_of_nonneg_right B1 (by positivity)),
    (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans cl,
    cr.trans (mul_le_mul_of_nonneg_right B2 (by positivity))⟩
end Shellsort.F09.Rate
end
