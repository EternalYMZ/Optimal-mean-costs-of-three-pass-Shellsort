import P01Proofs.LiftBudget

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology BigOperators

private theorem bounded_prefix {f : ℕ → ℝ} {C : ℝ} (ev : ∀ᶠ i in atTop, f i ≤ C) :
    ∃ B : ℝ, 0<B ∧ ∀ i, f i≤B := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp ev
  let v := ∑ i ∈ Finset.range j, |f i|
  have vn : 0≤v := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨|C|+1+v, by positivity, fun i => ?_⟩
  by_cases early : i<j
  · have b : |f i|≤v := Finset.single_le_sum (fun k _ => abs_nonneg (f k)) (Finset.mem_range.mpr early)
    linarith only [b, abs_nonneg C, le_abs_self (f i)]
  · linarith only [hj i (by omega), le_abs_self C, vn]

theorem ragged_regret {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d)
    (b : Bool) (w : ∀ i, LegalThreePassPair (N i/d)) {C : ℝ}
    (cap : ∀ᶠ i in atTop, normCost (w i) ≤ C) :
    Tendsto (fun i => quotientLift hd b (w i)/sizeScale (N i) -
      (pairThreeMean b (w i)/sizeScale (N i/d)/Real.sqrt d + finalCoefficient d)) atTop (𝓝 0) := by
  obtain ⟨B,bp,all⟩ := bounded_prefix cap
  apply tendsto_of_subseq_tendsto
  intro ns ng
  obtain ⟨e,a,z,φ,ep,ap,zp,inc,gd,al,bl⟩ := budget_convergent_subsequence
    (fun i => N (ns i)/d) (fun i => w (ns i)) B bp (fun i => all (ns i))
  let J i := N (ns (φ i))
  let u i := w (ns (φ i))
  have jg : Tendsto J atTop atTop := (grow.comp ng).comp inc.tendsto_atTop
  have mg := quotient_grows jg hd
  have big := ragged_critical_limit jg hd b u ep ap zp gd al bl
  have small : Tendsto (fun i => pairThreeMean b (u i)/sizeScale (J i/d)) atTop (𝓝 (K e a z)) := by
    cases b
    · exact actual_threePass_critical_law _ u e a z mg ep ap zp gd al bl
    · exact fixed_divisor_comparison_limit actual_threePass_critical_law _ u e a z mg ep ap zp gd al bl
  refine ⟨φ, ?_⟩
  simpa only [sub_self] using big.sub ((small.div_const (Real.sqrt d)).add (tendsto_const_nhds (x:=finalCoefficient d)))

def shortResidue (d : ℕ) (hd : 0<d) : Fin d := ⟨d-1,by omega⟩

theorem short_size (n d : ℕ) (hd : 0<d) : lengthAt n d (shortResidue d hd) = n/d := by
  have h : ¬(shortResidue d hd).val<n%d := by change ¬d-1<n%d; have := Nat.mod_lt n hd; omega
  simp [lengthAt, sourceTrialLength, h]

private theorem short_le {n d : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair (n/d)) :
    threePassPairMeanShifts w ≤ quotientLift hd b w := by
  let H := w.val.1.val
  let G := w.val.2.val
  have hH : 0<H := by have := w.property; dsimp [H]; omega
  have hG : 0<G := by have := w.property; dsimp [G]; omega
  let μ r := fixedPairMean (lengthAt n d r) H G hH hG b
  have nn (r) : 0≤μ r := by change 0≤uniformAverage _; unfold uniformAverage; positivity
  have lb : threePassPairMeanShifts w ≤ μ (shortResidue d hd) := by
    dsimp only [μ]
    rw [short_size]
    cases b
    · exact le_rfl
    · exact (uniform_threePassComparisonCost_bounds _ H G hH hG).1
  unfold quotientLift
  rw [uniform_four_pass]
  exact (lb.trans (Finset.single_le_sum (f:=μ) (fun r _ => nn r) (Finset.mem_univ _))).trans
    (le_add_of_nonneg_right (by unfold uniformAverage; positivity))

theorem lift_limit_iff {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d)
    (b : Bool) (w : ∀ i, LegalThreePassPair (N i/d)) (K₀ : ℝ) :
    Tendsto (fun i => quotientLift hd b (w i)/sizeScale (N i)) atTop (𝓝 (K₀/Real.sqrt d+finalCoefficient d)) ↔
      Tendsto (fun i => pairThreeMean b (w i)/sizeScale (N i/d)) atTop (𝓝 K₀) := by
  let m i := N i/d
  let M i := pairThreeMean b (w i)/sizeScale (m i)
  let V i := quotientLift hd b (w i)/sizeScale (N i)
  let x := K₀/Real.sqrt d+finalCoefficient d
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have sp := Real.sqrt_pos.2 dp
  have den i : 0<sizeScale (m i) := by
    have h : 0<m i := lt_of_le_of_lt (Nat.zero_le _) (w i).val.1.isLt
    exact mul_pos (by exact_mod_cast h) (Real.sqrt_pos.2 (by exact_mod_cast h))
  constructor
  · intro limit
    let a := (1/(d:ℝ))*Real.sqrt (1/(d:ℝ))
    have ap : 0<a := by dsimp [a]; positivity
    have wt := class_weight grow hd (shortResidue d hd)
    simp_rw [short_size] at wt
    have hi : ∀ᶠ i in atTop, a/2 < sizeScale (m i)/sizeScale (N i) :=
      wt.eventually (lt_mem_nhds (by linarith : a/2<a))
    have cap : ∀ᶠ i in atTop, normCost (w i) ≤ (x+1)/(a/2) := by
      filter_upwards [hi,limit.eventually_lt_const (show x<x+1 by linarith)] with i lo up
      have non : 0≤normCost (w i) := by unfold normCost threePassPairMeanShifts uniformAverage; positivity
      have u := div_le_div_of_nonneg_right (short_le hd b (w i))
        (by dsimp [sizeScale]; positivity : 0≤sizeScale (N i))
      have eq : normCost (w i)*(sizeScale (m i)/sizeScale (N i)) = threePassPairMeanShifts (w i)/sizeScale (N i) := by
        change _/sizeScale (m i)*_=_
        have t := den i
        field_simp
      apply (le_div_iff₀ (by positivity : 0<a/2)).mpr
      exact (mul_le_mul_of_nonneg_left lo.le non).trans ((eq.le.trans u).trans up.le)
    have err := ragged_regret grow hd b w cap
    have comb := (((limit.sub err).sub (tendsto_const_nhds (x:=finalCoefficient d))).mul_const (Real.sqrt d))
    convert comb using 2
    · field_simp; ring
    · field_simp; ring
  · intro limit
    have cap : ∀ᶠ i in atTop, normCost (w i) ≤ K₀+1 := by
      filter_upwards [limit.eventually_lt_const (show K₀<K₀+1 by linarith)] with i hi
      apply le_trans _ hi.le
      apply div_le_div_of_nonneg_right _ (den i).le
      cases b
      · exact le_rfl
      · exact (uniform_threePassComparisonCost_bounds _ _ _ _ _).1
    have err := ragged_regret grow hd b w cap
    simpa only [zero_add, sub_add_cancel] using err.add
      ((limit.div_const (Real.sqrt d)).add (tendsto_const_nhds (x:=finalCoefficient d)))

end Shellsort.F09.FourPass
end
