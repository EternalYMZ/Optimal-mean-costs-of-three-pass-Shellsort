import P01Proofs.LiftBudget

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology BigOperators

private theorem min_le_fixed {m H G : ℕ} (hm : 16≤m) (hH : 0<H) (hG : 0<G)
    (p : H<m) (q : G<H) (l : 2≤G) (b : Bool) :
    threeMinimum m hm b ≤ fixedPairMean m H G hH hG b := by
  let v : LegalThreePassPair m := ⟨(⟨H,p⟩,⟨G,q.trans p⟩),l,q⟩
  cases b
  · exact Finset.inf'_le threePassPairMeanShifts (Finset.mem_univ v)
  · exact Finset.inf'_le threePassPairMeanComparisons (Finset.mem_univ v)

private theorem class_scale_pos {n : ℕ} (hn : 16≤n) : 0<sizeScale n :=
  mul_pos (by exact_mod_cast (show 0<n by omega)) (Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega)))

/-- At fixed d, minimize over every legal lifted word, including H=floor(n/d)
when the legal physical array has unequal class sizes. -/
theorem ragged_optimum_of_three {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d)
    (hn : ∀ i, 16≤N i/d) (b : Bool) (w : ∀ i, LegalThreePassPair (maxClass (N i) d hd))
    (best : ∀ i (v : LegalThreePassPair (maxClass (N i) d hd)), liftedMean hd b (w i) ≤ liftedMean hd b v)
    {Kstar : ℝ} (attained : ∃ a z : ℝ, 0<a ∧ 0<z ∧ K 1 a z=Kstar)
    (base : ∀ (J : ℕ → ℕ) (hJ : ∀ i, 16≤J i), Tendsto J atTop atTop →
      Tendsto (fun i => threeMinimum (J i) (hJ i) b / sizeScale (J i)) atTop (𝓝 Kstar)) :
    Tendsto (fun i => liftedMean hd b (w i)/sizeScale (N i)) atTop
      (𝓝 (Kstar/Real.sqrt d + finalCoefficient d)) := by
  let m i := N i/d
  let L := Kstar/Real.sqrt d + finalCoefficient d
  have mg := quotient_grows grow hd
  obtain ⟨a,z,ha,hz,hK⟩ := attained
  obtain ⟨v,vg,va,vz⟩ := recovery_family m hn mg 1 (by decide) a z ha hz
  have upperLimit := ragged_critical_limit grow hd b v (by decide : 0<1) ha hz vg va vz
  rw [hK] at upperLimit
  have npos i : 0<sizeScale (N i) :=
    class_scale_pos ((hn i).trans (Nat.div_le_self _ _))
  have upper i : liftedMean hd b (w i) ≤ quotientLift hd b (v i) :=
    best i (widen (class_range (N i) d ⟨0,hd⟩).1 (v i))
  let C := |L|+1
  have cp : 0<C := by dsimp [C]; positivity
  have cap : ∀ᶠ i in atTop, liftedMean hd b (w i) ≤ C*sizeScale (N i) := by
    have lt : L<C := by dsimp [C]; linarith [le_abs_self L]
    filter_upwards [upperLimit.eventually_lt_const lt] with i hi
    exact (upper i).trans ((div_le_iff₀ (npos i)).mp hi.le)
  have legal := eventually_legal_on_short grow hd b w cp cap
  let J (r : Fin d) i := lengthAt (N i) d r
  have large r i : 16≤J r i := (hn i).trans (class_range (N i) d r).1
  have jl r : Tendsto (J r) atTop atTop := tendsto_atTop_mono (fun i => (class_range (N i) d r).1) mg
  have each (r : Fin d) :
      Tendsto (fun i => threeMinimum (J r i) (large r i) b / sizeScale (N i)) atTop
        (𝓝 (Kstar*((1/(d:ℝ))*Real.sqrt (1/(d:ℝ))))) := by
    apply ((base (J r) (large r) (jl r)).mul (class_weight grow hd r)).congr
    intro i
    have jp := class_scale_pos (large r i)
    change _ / sizeScale (J r i) * (sizeScale (J r i) / sizeScale (N i)) = _
    field_simp
  have low := tendsto_finsetSum Finset.univ (fun r _ => each r)
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have eq : (∑ _r : Fin d, Kstar*((1/(d:ℝ))*Real.sqrt (1/(d:ℝ)))) = Kstar/Real.sqrt d := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp
  rw [eq] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.add (final_limit N grow hd b)) upperLimit
  · filter_upwards [legal] with i small
    unfold liftedMean
    rw [uniform_four_pass, add_div, Finset.sum_div]
    apply add_le_add_left
    apply Finset.sum_le_sum
    intro r _
    apply div_le_div_of_nonneg_right _ (npos i).le
    exact min_le_fixed (large r i) _ _ (small.trans_le (class_range (N i) d r).1)
      (w i).property.2 (w i).property.1 b
  · exact Filter.Eventually.of_forall fun i => div_le_div_of_nonneg_right (upper i) (npos i).le

end Shellsort.F09.FourPass
end
