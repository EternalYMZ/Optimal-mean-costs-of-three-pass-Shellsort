import P01Proofs.RaggedLimit

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology BigOperators

abbrev maxClass (n d : ℕ) (hd : 0<d) := lengthAt n d (⟨0,hd⟩:Fin d)

theorem class_range (n d : ℕ) (r : Fin d) :
    n/d ≤ lengthAt n d r ∧ lengthAt n d r ≤ n/d+1 := by
  unfold lengthAt sourceTrialLength
  split_ifs <;> omega

theorem quotient_grows {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 0<d) :
    Tendsto (fun i => N i/d) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [grow.eventually_ge_atTop (k*d)] with i hi
  exact (Nat.le_div_iff_mul_le hd).mpr hi

/-- A legal lifted word is specified by a legal table on its largest class. -/
def liftedMean {n d : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair (maxClass n d hd)) : ℝ :=
  uniformAverage (fun p : RankPlacement n => (fourCost hd (H:=w.val.1.val) (G:=w.val.2.val)
    (by have := w.property; omega) (by have := w.property; omega) b p : ℝ))

theorem legal_scaled_iff {n d H : ℕ} (hd : 0<d) : d*H<n ↔ H<maxClass n d hd := by
  simpa only [Fin.val_zero, Nat.zero_add] using (length_iff (n:=n) (v:=H) hd ⟨0,hd⟩).symm

def widen {m j : ℕ} (le : m≤j) (w : LegalThreePassPair m) : LegalThreePassPair j :=
  ⟨(w.val.1.castLE le, w.val.2.castLE le), w.property⟩

theorem scale_lift (n d : ℕ) (hd : 0<d) : (n:ℝ)≤d*(maxClass n d hd) := by
  exact_mod_cast (show n≤d*maxClass n d hd by
    by_contra! hr
    exact (Nat.lt_irrefl _) ((legal_scaled_iff hd).mp hr))

theorem mean_on_largest_le {n d : ℕ} (hd : 0<d) (b : Bool)
    (w : LegalThreePassPair (maxClass n d hd)) :
    threePassPairMeanShifts w ≤ liftedMean hd b w := by
  let H := w.val.1.val
  let G := w.val.2.val
  have hH : 0<H := by have := w.property; dsimp [H]; omega
  have hG : 0<G := by have := w.property; dsimp [G]; omega
  have above : threePassPairMeanShifts w ≤ fixedPairMean (maxClass n d hd) H G hH hG b := by
    cases b
    · exact le_rfl
    · exact (uniform_threePassComparisonCost_bounds _ H G hH hG).1
  apply above.trans
  unfold liftedMean
  rw [uniform_four_pass]
  let μ r := fixedPairMean (lengthAt n d r) H G hH hG b
  have nn (r) : 0 ≤ μ r := by
    change 0 ≤ uniformAverage _
    unfold uniformAverage
    positivity
  have single := Finset.single_le_sum (f:=μ) (fun r _ => nn r) (Finset.mem_univ (⟨0,hd⟩:Fin d))
  have last : 0≤tailMean n d b := by unfold tailMean uniformAverage; positivity
  exact single.trans (le_add_of_nonneg_right last)

theorem eventually_legal_on_short {N : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    {d : ℕ} (hd : 0<d) (b : Bool) (w : ∀ i, LegalThreePassPair (maxClass (N i) d hd))
    {C : ℝ} (hc : 0<C) (budget : ∀ᶠ i in atTop, liftedMean hd b (w i) ≤ C * sizeScale (N i)) :
    ∀ᶠ i in atTop, (w i).val.1.val < N i/d := by
  let J i := maxClass (N i) d hd
  have jg : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (class_range (N i) d ⟨0,hd⟩).1)
    (quotient_grows grow hd)
  have jr := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp jg)
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  let W := C*d*Real.sqrt d
  have wp : 0<W := mul_pos (mul_pos hc dp) (Real.sqrt_pos.2 dp)
  obtain ⟨L, hL, rect⟩ := threePass_budget_rectangle W wp
  filter_upwards [budget, jr.eventually_ge_atTop (2*L+2), jg.eventually_ge_atTop 4] with i cost big large
  have cap := scale_lift (N i) d hd
  change (N i:ℝ)≤d*J i at cap
  have root := Real.sqrt_le_sqrt cap
  rw [Real.sqrt_mul dp.le] at root
  have norm : C*sizeScale (N i) ≤ W*J i*Real.sqrt (J i) := by
    have q := mul_le_mul cap root (Real.sqrt_nonneg _) (by positivity)
    dsimp [sizeScale, W]
    linarith only [mul_le_mul_of_nonneg_left q hc.le]
  have v := rect (J i) (w i).val.1.val (w i).val.2.val (w i).val.1.isLt (w i).property.2
    (w i).property.1 ((mean_on_largest_le hd b (w i)).trans (cost.trans norm))
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (J i))
  change 2*L+2≤Real.sqrt (J i) at big
  have dlarge : (4:ℝ)≤J i := by exact_mod_cast large
  have enough : L*Real.sqrt (J i)+1 < J i := by
    nlinarith only [sq, hL, big, dlarge, mul_nonneg (sub_nonneg.mpr big) (Real.sqrt_nonneg (J i))]
  have val : (w i).val.1.val + 1 < J i := by
    exact_mod_cast (show ((w i).val.1.val:ℝ)+1<J i by linarith only [v.2.1,enough])
  have ceil := (class_range (N i) d ⟨0,hd⟩).2
  change J i ≤ N i/d+1 at ceil
  omega

end Shellsort.F09.FourPass
end
