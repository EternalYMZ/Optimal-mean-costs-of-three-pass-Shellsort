import P01Proofs.ArcTraceSharp
import Shellsort.SourceArcBlocks

noncomputable section
namespace Shellsort.FiniteLower
open Finset MeasureTheory
open scoped BigOperators

private theorem per_count {A V : ℝ} (hA : A/144 ≤ V) (hV : 3/64 ≤ V) :
    Real.sqrt A/64 ≤ V/Real.sqrt (1+6*V) := by
  have vp : 0<V := by linarith
  apply (div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))).mpr
  by_cases ap : 0≤A
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt ap,Real.sq_sqrt (by positivity)]
    have b : A ≤ 144*V := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right b (show 0≤1+6*V by positivity),
      mul_nonneg vp.le (sub_nonneg.mpr hV),sq_nonneg V]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ap),zero_mul]; positivity

private theorem source_bounds {g h m rem ell : ℕ} (o : Fin h) (t : ℝ) (y : ℕ)
    (hc : h.Coprime g) (hg : 2≤g) (hgh : g≤h) (hm : 0<m) (hell : 0<ell) (hl : ell<g)
    (lo : 1/4≤t) (hi : t≤3/4) :
    let A := (h:ℝ)/g*min ((min ell (g-ell):ℕ):ℝ) (Real.sqrt m)
    A/144 ≤ sourceArcVariance h g m rem ell o t y ∧ 3/64 ≤ sourceArcVariance h g m rem ell o t y := by
  have gp : 0<g := by omega
  have ht : t∈Set.Icc 0 1 := ⟨by linarith,by linarith⟩
  have eqT := fullArcTrace_eq_canonical h g o.val ell y m t gp hc hl.le
  obtain ⟨u,hu,hu'⟩ := exists_coprime_source_phase h g (o.val%g) (o.val+h*y+h) gp hc (Nat.mod_lt _ gp)
  have emp := fullArcMarginal_affine h g o.val ell y m u t hc hl.le
  have per : fullArcVar h g o.val ell y m (o.val%g) t = fullArcVar h g o.val ell y m o.val t := by
    simp [fullArcVar,fullArcMarginal,Nat.mod_add_mod]
  have half : 2*fullArcVar h g o.val ell y m o.val t ≤ fullArcTrace h g o.val ell y m t := by
    rw [←per,←hu',fullArcVar,emp,eqT]
    exact canonicalArcProb_half g ell m t ⟨u,hu⟩ gp hl.le ht
  have source := sourceArcVariance_lower_of_max h g m rem ell o t y ht half
  rw [eqT] at source
  let d : ℝ := (h/g:ℕ)
  let ratio := (h:ℝ)/g
  let x := min ((min ell (g-ell):ℕ):ℝ) (Real.sqrt m)
  have gp' : (0:ℝ)<g := by exact_mod_cast gp
  have d1 : (1:ℝ)≤d := by dsimp [d]; exact_mod_cast (show 1≤h/g from Nat.div_pos hgh gp)
  have up : ratio≤d+1 := by
    apply (div_le_iff₀ gp').mpr
    dsimp [d]
    exact_mod_cast (Nat.lt_mul_div_succ h gp).le.trans_eq (Nat.mul_comm _ _)
  have a : ratio/16≤(1-t)*(d-1/2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤d-1/2 by linarith)]
  have b : 1/8≤(1-t)*(d-1/2) := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤d-1/2 by linarith)]
  have trace := trace_sharp gp hell hl hm lo hi
  change 3/8 ≤ _ ∧ x/9 ≤ _ at trace
  have x0 : 0≤x := le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  change ratio*x/144 ≤ _ ∧ _
  constructor
  · apply le_trans _ source
    have prod := mul_le_mul a trace.2 (by positivity) (by linarith)
    linarith
  · apply le_trans _ source
    have prod := mul_le_mul b trace.1 (by norm_num : (0:ℝ)≤3/8) (by linarith)
    linarith

theorem uniform_arc_lower {n h : ℕ} (hh : 0<h) (g ell : ℕ) (i : Fin n) (K A : ℝ)
    (variance : ∀ t : ℝ, 1/4 ≤ t → t ≤ 3/4 →
      let coord := positionChainEquiv n h hh i
      ∀ a, A/144 ≤ sourceArcVariance h g (n/h) (n%h) ell coord.1 t (ownerBitCount coord.2 a) ∧
        3/64 ≤ sourceArcVariance h g (n/h) (n%h) ell coord.1 t (ownerBitCount coord.2 a)) :
    Real.sqrt A/128 ≤ uniformAverage (fun p : RankPlacement n =>
      |(taggedSubsetArcCount h g ell i (tagLowerState p i).val : ℝ)-K|) := by
  let coord := positionChainEquiv n h hh i
  let f (b : TaggedSubset i) := |(taggedSubsetArcCount h g ell i b.val : ℝ)-K|
  let F (z : Fin n → Bool) := |(taggedSubsetArcCount h g ell i (fullBitsSubset i z) : ℝ)-K|
  let R (t : ℝ) := mean (bernoulliVectorWeight t n) F
  have central (t : ℝ) (htl : 1/4 ≤ t) (htu : t ≤ 3/4) : Real.sqrt A/64 ≤ R t := by
    have ht : 0 ≤ t ∧ t ≤ 1 := ⟨by linarith,by linarith⟩
    apply le_trans _ (fullBits_pivotArc_abs_lower hh g ell i t K ht)
    let w := sourceCoordinateWeight h (n/h) (n%h) t coord.1
    rw [← mean_const w (sourceCoordinateWeight_sum h (n/h) (n%h) t coord.1) (Real.sqrt A/64)]
    apply Finset.sum_le_sum
    intro a _
    exact mul_le_mul_of_nonneg_left (per_count (variance t htl htu a).1 (variance t htl htu a).2)
      (sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht coord.1 a)
  have hcont : Continuous R := bernoulli_product_mean_continuous F
  change _ ≤ uniformAverage (fun p : RankPlacement n => f (tagLowerState p i))
  rw [uniform_tagged_bernoulli_mixture]
  have full (t : ℝ) : R t = mean
      (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
      (fun x => f ((omittedBitsSubsetEquiv i) x)) := by
    rw [← bernoulli_mean_add_dummy]
    rfl
  simp_rw [← full]
  have pos : 0 ≤ᵐ[volume.restrict (Set.Ioc (0:ℝ) 1)] R := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact Finset.sum_nonneg fun z _ => mul_nonneg
      (bernoulliVectorWeight_nonneg t ⟨ht.1.le,ht.2⟩ n z) (abs_nonneg _)
  calc
    Real.sqrt A / 128 = ∫ _t : ℝ in (1/4)..(3/4), Real.sqrt A/64 := by simp; ring
    _ ≤ ∫ t : ℝ in (1/4)..(3/4), R t :=
      intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) (fun t ht => central t ht.1 ht.2)
    _ ≤ _ := intervalIntegral.integral_mono_interval (by norm_num) (by norm_num)
      (by norm_num) pos (hcont.intervalIntegrable _ _)

theorem physical_arc_lower {n h g ell : ℕ} (hhn : h≤n) (hgh : g≤h) (hg : 2≤g)
    (hc : h.Coprime g) (hell : 0<ell) (hl : ell<g) (i : Fin n) (K : ℝ) :
    Real.sqrt ((h:ℝ)/g*min ((min ell (g-ell):ℕ):ℝ) (Real.sqrt (n/h:ℕ)))/128 ≤
    uniformAverage (fun p : RankPlacement n =>
      |(taggedSubsetArcCount h g ell i (tagLowerState p i).val:ℝ)-K|) :=
  uniform_arc_lower (by omega) g ell i K _ (fun t lo hi a =>
    source_bounds _ t _ hc hg hgh (Nat.div_pos hhn (by omega)) hell hl lo hi)

end Shellsort.FiniteLower
end
