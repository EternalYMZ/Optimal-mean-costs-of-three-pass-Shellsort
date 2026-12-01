import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

noncomputable section
namespace Shellsort.F09.FourPass.Law

/-- Coefficient in the four-pass residue decomposition for a fixed positive divisor. -/
def coefficient (K d : ℝ) : ℝ := (K + Real.sqrt Real.pi / 8 * (d-1)) / Real.sqrt d

private theorem sqrt_bounds :
    0.22155673135 < Real.sqrt Real.pi / 8 ∧ Real.sqrt Real.pi / 8 < 0.22155673138 ∧
    1.41421356236 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421356239 := by
  have lo : (8*0.22155673135:ℝ)^2 < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hi : Real.pi < (8*0.22155673138:ℝ)^2 := lt_trans Real.pi_lt_d20 (by norm_num)
  have a := Real.sqrt_lt_sqrt (by positivity) lo
  have b := Real.sqrt_lt_sqrt Real.pi_pos.le hi
  rw [Real.sqrt_sq (by norm_num)] at a b
  have e := Real.sqrt_lt_sqrt (by positivity) (show (1.41421356236:ℝ)^2 < 2 by norm_num)
  have f := Real.sqrt_lt_sqrt (by positivity) (show (2:ℝ) < 1.41421356239^2 by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at e f
  exact ⟨by linarith, by linarith, e, f⟩

/-- The coefficient increases strictly from divisor two, on the entire real half-line. -/
theorem strictMono_coefficient {K : ℝ} (upper : K < (60827485406:ℝ)/100000000000) : StrictMonoOn (coefficient K) (Set.Ici 2) := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have sa := Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ha)
  have sb := Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hb)
  have inc := Real.sqrt_lt_sqrt (by linarith) hab
  have qa := Real.sq_sqrt (le_of_lt (by linarith : 0<a))
  have qb := Real.sq_sqrt (le_of_lt (by linarith : 0<b))
  have prodBound : 2 ≤ Real.sqrt a * Real.sqrt b := by
    nlinarith only [ha, qa, mul_pos sa (sub_pos.mpr inc)]
  let c := Real.sqrt Real.pi / 8
  have clo : 0.22155673135 < c := sqrt_bounds.1
  have margin : 0 < c*(Real.sqrt a*Real.sqrt b+1)-K := by
    nlinarith only [upper, clo,
      mul_nonneg (show 0≤c by linarith) (sub_nonneg.mpr prodBound)]
  change (K+c*(a-1))/Real.sqrt a < (K+c*(b-1))/Real.sqrt b
  apply (div_lt_div_iff₀ sa sb).mpr
  rw [← qa, ← qb, Real.sqrt_sq sa.le, Real.sqrt_sq sb.le]
  nlinarith only [mul_pos (sub_pos.mpr inc) margin]

theorem unique_minimum {K : ℝ} (upper : K < (60827485406:ℝ)/100000000000) {d : ℕ} (hd : 2 ≤ d) :
    coefficient K 2 ≤ coefficient K d ∧ (coefficient K d = coefficient K 2 ↔ d = 2) := by
  rcases eq_or_lt_of_le hd with e | e
  · subst d; norm_num
  have hr : (2:ℝ)<d := by exact_mod_cast e
  have h := strictMono_coefficient upper (show (2:ℝ) ∈ Set.Ici 2 by exact (le_refl (2:ℝ)))
    (show (d:ℝ) ∈ Set.Ici 2 by exact hr.le) hr
  exact ⟨h.le, ⟨fun z => (ne_of_gt h z).elim, fun z => (ne_of_gt e z).elim⟩⟩

/-- Exact rational consequences of the kernel-proved bounds for the actual three-pass optimum. -/
theorem coefficient_two_bounds {K : ℝ} (kl : (60822153:ℝ)/100000000 ≤ K) (kh : K < (60827485406:ℝ)/100000000000) :
    0.5867418 < coefficient K 2 ∧ coefficient K 2 < 0.5867796 ∧
    0.0214796 < K - coefficient K 2 := by
  obtain ⟨cl,ch,sl,sh⟩ := sqrt_bounds
  have s : (0:ℝ)<Real.sqrt 2 := by positivity
  unfold coefficient
  norm_num only [show (2:ℝ)-1 = 1 by norm_num, mul_one]
  refine ⟨(lt_div_iff₀ s).mpr (by linarith), (div_lt_iff₀ s).mpr (by linarith), ?_⟩
  suffices v : (K + Real.sqrt Real.pi/8)/Real.sqrt 2 < K-0.0214796 by linarith
  apply (div_lt_iff₀ s).mpr
  have lower := mul_nonneg (sub_nonneg.mpr kl) (by linarith : 0 ≤ Real.sqrt 2-1)
  linarith only [lower, sl, ch, sh]

end Shellsort.F09.FourPass.Law
end
