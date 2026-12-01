import P01Proofs.AppendixNormalized

noncomputable section
namespace Shellsort.FiniteLower
open Real

/-- Appendix 06, Lemma p1-lem:coprime-scales, with the explicit paper constants. -/
theorem coprime_scales {n h g : ℕ} (hhn : h<n) (hgh : g<h) (hg : 2≤g)
    (hc : h.Coprime g) {K : ℝ} (kp : 0<K)
    (budget : uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g (by omega) (by omega):ℝ)) ≤ K*((n:ℝ)*sqrt n)) :
    let c := 1/(4*K+1)
    let bound := 512*sqrt 2*K
    let U := max bound (sqrt 2*bound^2)
    c≤(h:ℝ)/sqrt n ∧ (h:ℝ)/sqrt n≤K*U/transferAlpha ∧
      transferAlpha*sqrt c/K≤(g:ℝ)/sqrt (sqrt n) ∧ (g:ℝ)/sqrt (sqrt n)≤U/sqrt c := by
  have hh : 0<h := by omega
  have gp : 0<g := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  have gr : 0<(g:ℝ) := by exact_mod_cast gp
  let s := sqrt (n:ℝ)
  let a := (h:ℝ)/s
  let u := (g:ℝ)*sqrt h/s
  let A := uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh:ℝ))
  let B := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g gp:ℝ))
  let C := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))
  let c := 1/(4*K+1)
  let D := 512*sqrt 2*K
  let U := max D (sqrt 2*D^2)
  have sp : 0<s := sqrt_pos.mpr np
  have ap : 0<a := by dsimp [a]; positivity
  have up : 0<u := by dsimp [u]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have dp : 0<D := by dsimp [D]; positivity
  have alpha : 0<transferAlpha := by dsimp [transferAlpha]; positivity
  have f0 : 0<fourthTwo := by dsimp [fourthTwo]; positivity
  have two : fourthTwo^2=sqrt 2 := sq_sqrt (sqrt_nonneg _)
  have A0 : 0≤A := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
  have B0 : 0≤B := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
  have C0 : 0≤C := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
  rw [uniform_threePassInsertionCost_decomposition n h g hh gp] at budget
  change A+B+C ≤ K*((n:ℝ)*s) at budget
  obtain ⟨l1,l2,l3⟩ := normalized_lower hhn hgh hg hc
  change 1/(4*a)-1/(4*s)≤A/(n*s) at l1
  change transferAlpha*a/u≤(B+C)/(n*s) at l2
  change min u (sqrt u/fourthTwo)/(512*sqrt 2)≤(B+C)/(n*s) at l3
  have b1 := l1.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [budget,B0,C0] : A≤K*((n:ℝ)*s)))
  have tail : (B+C)/(n*s)≤K := (div_le_iff₀ (by positivity)).mpr (by linarith only [budget,A0])
  have b2 := (div_le_iff₀ up).mp (l2.trans tail)
  have b3 : min u (sqrt u/fourthTwo)≤D := by
    simpa only [D,mul_comm K] using (div_le_iff₀ (by positivity)).mp (l3.trans tail)
  have sl : 1≤s := one_le_sqrt.mpr (by exact_mod_cast (show 1≤n by omega))
  have al : c≤a := by
    have small : 1/(4*s)≤1/4 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    have z : 1/(4*a)≤K+1/4 := by linarith only [b1,small]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [(div_le_iff₀ (by positivity)).mp z]
  have ul : u≤U := by
    rcases le_total u (sqrt u/fourthTwo) with e|e
    · exact ((min_eq_left e) ▸ b3).trans (le_max_left ..)
    · rw [min_eq_right e] at b3
      have z := mul_self_le_mul_self (sqrt_nonneg u) ((div_le_iff₀ f0).mp b3)
      rw [←sq,sq_sqrt up.le,←sq,mul_pow,two] at z
      apply le_trans _ (le_max_right ..)
      linarith only [z]
  have au : a≤K*U/transferAlpha := (le_div_iff₀ alpha).mpr
    (by linarith only [b2,mul_le_mul_of_nonneg_left ul kp.le])
  have asp : 0<sqrt a := sqrt_pos.mpr ap
  have csp : 0<sqrt c := sqrt_pos.mpr cp
  have scl := sqrt_le_sqrt al
  have hq : (g:ℝ)/sqrt s = u/sqrt a := by
    dsimp only [u,a]; rw [sqrt_div hp.le]
    have sr := sq_sqrt sp.le
    have sh := sqrt_pos.mpr hp
    field_simp
    nlinarith only [sr]
  change c≤a ∧ a≤K*U/transferAlpha ∧ transferAlpha*sqrt c/K≤(g:ℝ)/sqrt s ∧ (g:ℝ)/sqrt s≤U/sqrt c
  rw [hq]; refine ⟨al,au,?_,?_⟩
  · apply (div_le_div_iff₀ kp asp).mpr
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scl alpha.le) asp.le
    rw [mul_assoc transferAlpha (sqrt a),mul_self_sqrt ap.le] at z
    linarith only [z,b2]
  · apply (div_le_div_iff₀ asp csp).mpr
    exact (mul_le_mul_of_nonneg_left scl up.le).trans (mul_le_mul_of_nonneg_right ul asp.le)
end Shellsort.FiniteLower
end
