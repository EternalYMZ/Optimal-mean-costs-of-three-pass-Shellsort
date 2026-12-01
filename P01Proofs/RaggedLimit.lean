import P01Proofs.RaggedLift

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology BigOperators

def sizeScale (n : ℕ) : ℝ := (n:ℝ)*Real.sqrt n

/-- Each physical class, rounded up or down, has the same normalization asymptotically. -/
theorem class_weight {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d) (r : Fin d) :
    Tendsto (fun i => sizeScale (lengthAt (N i) d r)/sizeScale (N i)) atTop
      (𝓝 ((1/(d:ℝ))*Real.sqrt (1/(d:ℝ)))) := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have nr : Tendsto (fun i => (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have div : Tendsto (fun i => (N i:ℝ)/d) atTop atTop := nr.atTop_div_const dp
  have floor := tendsto_nat_floor_div_atTop.comp div
  have f : Tendsto (fun i => ((N i/d:ℕ):ℝ)/(N i)) atTop (𝓝 (1/(d:ℝ))) := by
    apply (floor.div_const (d:ℝ)).congr'
    filter_upwards [grow.eventually_ge_atTop 1] with i hi
    have np : (0:ℝ)<N i := by exact_mod_cast hi
    simp only [Function.comp_def, Nat.floor_div_eq_div]
    field_simp
  have z : Tendsto (fun i => (1:ℝ)/(N i)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop nr
  have ratio : Tendsto (fun i => (lengthAt (N i) d r:ℝ)/(N i)) atTop (𝓝 (1/(d:ℝ))) := by
    have u := (f.add z).if' (p:=fun i => r.val < N i % d) (by simpa using f)
    apply (show Tendsto _ atTop (𝓝 (1/(d:ℝ))) by simpa only [add_zero] using u).congr
    intro i
    by_cases e : r.val < N i%d <;> simp [lengthAt, sourceTrialLength, e, add_div]
  apply (ratio.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ratio)).congr
  intro i
  dsimp [sizeScale, Function.comp_def]
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  ring

private theorem law_both {M : ℕ → ℕ} (w : ∀ i, LegalThreePassPair (M i)) (b : Bool) {d : ℕ}
    {a z : ℝ} (grow : Tendsto M atTop atTop) (hd : 0<d) (ha : 0<a) (hz : 0<z)
    (gcd : ∀ᶠ i in atTop, divisor (w i)=d)
    (aLim : Tendsto (fun i => scaleA (w i)) atTop (𝓝 a))
    (zLim : Tendsto (fun i => scaleB (w i)) atTop (𝓝 z)) :
    Tendsto (fun i => pairThreeMean b (w i)/sizeScale (M i)) atTop (𝓝 (K d a z)) := by
  cases b
  · exact actual_threePass_critical_law M w d a z grow hd ha hz gcd aLim zLim
  · exact fixed_divisor_comparison_limit actual_threePass_critical_law M w d a z grow hd ha hz gcd aLim zLim

def quotientLift {n d : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair (n/d)) : ℝ :=
  uniformAverage (fun p : RankPlacement n => (fourCost hd (H:=w.val.1.val) (G:=w.val.2.val)
    (by have := w.property; omega) (by have := w.property; omega) b p : ℝ))

/-- Every critical quotient family transfers at every length, including oscillating remainders. -/
theorem ragged_critical_limit {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d)
    (b : Bool) (w : ∀ i, LegalThreePassPair (N i/d)) {e : ℕ} {a z : ℝ}
    (he : 0<e) (ha : 0<a) (hz : 0<z) (gcd : ∀ᶠ i in atTop, divisor (w i)=e)
    (aLim : Tendsto (fun i => scaleA (w i)) atTop (𝓝 a))
    (zLim : Tendsto (fun i => scaleB (w i)) atTop (𝓝 z)) :
    Tendsto (fun i => quotientLift hd b (w i)/sizeScale (N i)) atTop
      (𝓝 (K e a z/Real.sqrt d + finalCoefficient d)) := by
  let m i := N i/d
  have mg : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [grow.eventually_ge_atTop (k*d)] with i hi
    exact (Nat.le_div_iff_mul_le hd).mpr hi
  have succ : Tendsto (fun i => m i+1) atTop atTop := tendsto_atTop_mono (fun i => Nat.le_succ _) mg
  have short := law_both w b mg he ha hz gcd aLim zLim
  have al := promote_scales mg w aLim zLim
  have long := law_both (fun i => promote (w i)) b succ he ha hz gcd al.1 al.2
  let H i := (w i).val.1.val
  let G i := (w i).val.2.val
  have hH i : 0<H i := by have := (w i).property; dsimp [H]; omega
  have hG i : 0<G i := by have := (w i).property; dsimp [G]; omega
  let μ i j := fixedPairMean j (H i) (G i) (hH i) (hG i) b
  have sizes {i j} (jdef : j=m i ∨ j=m i+1) :
      (if j=m i then pairThreeMean b (w i) else pairThreeMean b (promote (w i))) = μ i j := by
    rcases jdef with rfl | rfl <;> simp <;> cases b <;> rfl
  have localLimit (r : Fin d) : Tendsto (fun i => μ i (lengthAt (N i) d r)/sizeScale (N i)) atTop
      (𝓝 (K e a z*((1/(d:ℝ))*Real.sqrt (1/(d:ℝ))))) := by
    have cond := (long.if' (p:=fun i => r.val < N i%d) short)
    have ratio : Tendsto (fun i => μ i (lengthAt (N i) d r)/sizeScale (lengthAt (N i) d r))
        atTop (𝓝 (K e a z)) := by
      apply cond.congr
      intro i
      by_cases e' : r.val<N i%d
      · simp only [e', ite_true, lengthAt, sourceTrialLength]
        exact congrArg (fun x : ℝ => x/sizeScale (m i+1)) (by simpa using sizes (i:=i) (j:=m i+1) (Or.inr rfl))
      · simp only [e', ite_false, lengthAt, sourceTrialLength]
        exact congrArg (fun x : ℝ => x/sizeScale (m i)) (by simpa using sizes (i:=i) (j:=m i) (Or.inl rfl))
    apply (ratio.mul (class_weight grow hd r)).congr'
    filter_upwards [mg.eventually_ge_atTop 1] with i hi
    have lpos : 0<lengthAt (N i) d r := by unfold lengthAt sourceTrialLength; change 1≤N i/d at hi; split_ifs <;> omega
    have p : 0<sizeScale (lengthAt (N i) d r) := mul_pos (by exact_mod_cast lpos) (Real.sqrt_pos.2 (by exact_mod_cast lpos))
    field_simp
  have summed := tendsto_finsetSum Finset.univ (fun r _ => localLimit r)
  have tl := final_limit N grow hd b
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have const : (∑ _r : Fin d, K e a z*((1/(d:ℝ))*Real.sqrt (1/(d:ℝ)) )) = K e a z/Real.sqrt d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
  rw [const] at summed
  apply (summed.add tl).congr
  intro i
  unfold quotientLift
  rw [uniform_four_pass, add_div, Finset.sum_div]
  rfl

end Shellsort.F09.FourPass
end
