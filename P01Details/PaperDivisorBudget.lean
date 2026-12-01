import P01Proofs.FirstFluctuation

noncomputable section
namespace Shellsort.FiniteLower
open Real

/-- A finite shift budget bounds the common divisor, with the explicit
constant in the introduction and Appendix 06. -/
theorem divisor_budget {n h g : ℕ} (hg : 0<g) (hh : 0<h) (hn : h≤n) {K : ℝ}
    (budget : uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g hh hg:ℝ)) ≤ K*((n:ℝ)*sqrt n)) :
    (h.gcd g:ℝ)≤max 1 (648*K^2) := by
  let d := h.gcd g
  by_cases small : d≤1
  · exact le_trans (by exact_mod_cast small : (d:ℝ)≤1) (le_max_left ..)
  have ds : 2≤d := by omega
  have dn : d≤n := (Nat.le_of_dvd hh (Nat.gcd_dvd_left h g)).trans hn
  have foot := (first_footrule_all ds dn).trans ((uniform_common_gap_footrule_le_twoPass n h g d
    (Nat.gcd_dvd_left h g) (Nat.gcd_dvd_right h g)).trans (uniform_threePass_checkpoint_transport n h g hh hg).2)
  have np : 0<(n:ℝ) := by exact_mod_cast hh.trans_le hn
  have sp : 0<sqrt (n:ℝ) := sqrt_pos.mpr np
  rw [sqrt_mul np.le] at foot
  have cap := (div_le_iff₀ (by positivity)).mp (foot.trans (mul_le_mul_of_nonneg_left budget (by norm_num)))
  have root : sqrt (d:ℝ)≤18*sqrt 2*K := by
    apply le_of_mul_le_mul_left (a:=(n:ℝ)*sqrt n) _ (mul_pos np sp)
    linarith only [cap]
  have sq := pow_le_pow_left₀ (sqrt_nonneg _) root 2
  rw [sq_sqrt (Nat.cast_nonneg _),mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)] at sq
  apply le_trans _ (le_max_right ..)
  linarith only [sq]

/-- The same finite divisor budget holds for the actual comparison counter. -/
theorem comparison_divisor_budget {n h g : ℕ} (hg : 0<g) (hh : 0<h) (hn : h≤n) {K : ℝ}
    (budget : uniformAverage (fun p : RankPlacement n =>
      (threePassComparisonCost p h g hh hg:ℝ)) ≤ K*((n:ℝ)*sqrt n)) :
    (h.gcd g:ℝ)≤max 1 (648*K^2) :=
  divisor_budget hg hh hn ((uniform_threePassComparisonCost_bounds n h g hh hg).1.trans budget)
end Shellsort.FiniteLower
end
