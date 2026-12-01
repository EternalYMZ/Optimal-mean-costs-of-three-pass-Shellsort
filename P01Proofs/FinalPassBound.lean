import Shellsort.F09SecondLimit

noncomputable section
namespace Shellsort.F09.FourPass
open Shellsort.F09Second Finset

private theorem count_upper {m : ℕ} {t : ℝ} (ht : 0≤t ∧ t≤1) (f : ℕ → ℝ)
    (step : ∀ z, f (z+1) ≤ f z) (ell s : ℕ) :
    countAverage (sourceTrialLength m ell s) t f ≤ countAverage m t f := by
  have b := countAverage_mono (n:=m) ht step
  unfold sourceTrialLength
  split_ifs
  · change mean _ _ ≤ _
    rw [bernoulli_count_succ_mean]
    change (1-t)*countAverage m t f + t*countAverage m t (fun z => f (z+1)) ≤ countAverage m t f
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr b)]
  · exact le_rfl

private theorem other_slots_upper (n h r y z : ℕ) (hh : 0<h) (hr : r<h) :
    (∑ j : Fin n, if j.val%h=r then 0 else slotReward h 1 r j.val y z) ≤
      ((h:ℝ)-1)*(((y-z:ℕ):ℝ)+1) := by
  let slots := Finset.univ.filter (fun j : Fin n => j.val%h≠r ∧ j.val<r+h*y ∧ z≤j.val/h)
  have eq : (∑ j : Fin n, if j.val%h=r then 0 else slotReward h 1 r j.val y z) = (slots.card:ℝ) := by
    unfold slots
    simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    apply sum_congr rfl
    intro j _
    simp only [slotReward, Nat.mod_one, true_and]
    split_ifs <;> tauto
  rw [eq]
  have le : slots.card ≤ ((range h).erase r ×ˢ Icc z y).card := by
    apply card_le_card_of_injOn (fun j : Fin n => (j.val%h,j.val/h))
    · intro j hj
      simp only [slots, mem_coe, mem_filter, mem_univ, true_and] at hj
      apply mem_product.mpr
      refine ⟨mem_erase.mpr ⟨hj.1,mem_range.mpr (Nat.mod_lt _ hh)⟩,mem_Icc.mpr ⟨hj.2.2,?_⟩⟩
      have ub : j.val<h*(y+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hh).mpr (by simpa [Nat.mul_comm] using ub))
    · intro a _ b _ e
      have eq := congrArg (fun u : ℕ × ℕ => u.1+h*u.2) e
      exact Fin.ext (by simpa only [Nat.mod_add_div] using eq)
  rw [card_product, card_erase_of_mem (mem_range.mpr hr), card_range, Nat.card_Icc] at le
  have b : slots.card ≤ (h-1)*((y-z)+1) := le.trans (Nat.mul_le_mul_left _ (by omega))
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (show 1≤h by omega)] using
    (Nat.cast_le (α:=ℝ)).mpr b

private theorem nonowner_one_upper (n h r y : ℕ) (t : ℝ) (hh : 0<h) (hr : r<h) (ht : 0≤t ∧ t≤1) :
    nonownerMean n h 1 r y t ≤ ((h:ℝ)-1)*positiveCount (n/h) t y+(h-1) := by
  let F (z : ℕ) := ∑ j : Fin n, if j.val%h=r then 0 else slotReward h 1 r j.val y z
  have upper : nonownerMean n h 1 r y t ≤ countAverage (n/h) t F := by
    dsimp only [F, nonownerMean]
    rw [countAverage_sum]
    apply sum_le_sum
    intro j _
    by_cases same : j.val%h=r
    · simp [same, countAverage, mean]
    · simp only [same, ite_false]
      apply count_upper ht
      intro z
      dsimp only [slotReward]
      split_ifs <;> grind
  have a := countAverage_mono (n:=n/h) ht (f:=F) (g:=fun z =>
    ((h:ℝ)-1)*((y-z:ℕ):ℝ)+(h-1)) (fun z => by
      have b := other_slots_upper n h r y z hh hr; dsimp [F]; linarith only [b])
  apply upper.trans (a.trans_eq ?_)
  unfold countAverage
  exact mean_affine _ _ (bernoulliVectorWeight_sum _ _) _ _

theorem tag_one_upper (n h : ℕ) (hh : 0<h) (i : Fin n) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    tagSourceMean n h 1 hh i t ≤ ((h:ℝ)-1)*(countDifference (n/h) (n/h) t/2)+2*(h-1) := by
  let c := positionChainEquiv n h hh i
  let Y := ownerBitCount c.2
  let w := sourceCoordinateWeight h (n/h) (n%h) t c.1
  let F := positiveCount (n/h) t
  have normalized : ∑ z, w z = 1 := sourceCoordinateWeight_sum _ _ _ _ _
  have upper := mean_mono' (sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht c.1)
    (fun z => nonowner_one_upper n h c.1.val (Y z) t hh c.1.isLt ht)
  rw [mean_affine _ _ normalized] at upper
  have own := (owner_positiveCount_bounds h (n/h) (n%h) c.1 c.2 t ht).2
  change mean w (fun z => F (Y z)) ≤ countDifference (n/h) (n/h) t / 2+1 at own
  change tagSourceMean n h 1 hh i t ≤ ((h:ℝ)-1)*mean w (fun z => F (Y z))+(h-1) at upper
  have hp : 1≤(h:ℝ) := by exact_mod_cast hh
  linarith only [upper, mul_le_mul_of_nonneg_left own (sub_nonneg.mpr hp)]

/-- Each pivot sees only h-1 other classes. Keeping the missing class on the upper
side gives the same leading term as the lower estimate for each fixed h. -/
theorem uniform_final_bounds (n h : ℕ) (hh : 0<h) :
    let A := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) 1 (by decide) : ℝ))
    let P := integratedDifference (n/h)/2
    n*(((h:ℝ)-1)*P-2*h) ≤ A ∧ A ≤ n*(((h:ℝ)-1)*P+2*(h-1)) := by
  dsimp only
  constructor
  · simpa only [Nat.cast_one, div_one] using (uniform_second_bounds n h 1 hh (by decide) hh).1
  rw [uniform_second_source_integral]
  let D := countDifference (n/h) (n/h)
  have cont : Continuous D := by
    change Continuous (countDifference (n/h) (n/h))
    unfold countDifference
    simp_rw [countAverage_eq_sum]
    unfold countMass
    fun_prop
  have each (i : Fin n) : (∫ t : ℝ in 0..1, tagSourceMean n h 1 hh i t) ≤
        ((h:ℝ)-1)*(integratedDifference (n/h)/2)+2*(h-1) := by
    have tc : Continuous (tagSourceMean n h 1 hh i) := by
      simp_rw [show tagSourceMean n h 1 hh i = fun t =>
        mean (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
          (fun z => (predecessorReward h 1 i ((omittedBitsSubsetEquiv i) z).val : ℝ)) from
            funext fun t => (tagIntegral_source_mean n h 1 hh i t).symm]
      exact bernoulli_product_mean_continuous _
    calc _ ≤ ∫ t : ℝ in 0..1, (((h:ℝ)-1)*(D t/2)+2*(h-1)) :=
           intervalIntegral.integral_mono_on zero_le_one (tc.intervalIntegrable _ _)
             (((continuous_const.mul (cont.div_const 2)).add continuous_const).intervalIntegrable _ _)
             (fun t ht => tag_one_upper n h hh i t ht)
         _ = _ := by
           rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
             intervalIntegral.integral_div, intervalIntegral.integral_const]
           · simp [D, integratedDifference]
           · exact (continuous_const.mul (cont.div_const 2)).intervalIntegrable _ _
           · exact continuous_const.intervalIntegrable _ _
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun i _ => each i))

end Shellsort.F09.FourPass
end
