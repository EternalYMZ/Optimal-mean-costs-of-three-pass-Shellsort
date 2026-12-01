import Shellsort.F09SecondLimit

noncomputable section
namespace Shellsort.F09Second
open Finset

/-- Coprimality allows the pivot's own arithmetic progression to be counted exactly. -/
theorem owner_window_exact (h g r y z : ℕ) (hh : 0<h) (hg : 0<g) (hr : r<h)
    (cop : h.Coprime g) :
    (((windowSlots h g (r+h*y) z).filter (fun j => j%h=r)).card) = (y-z)/g := by
  have eqv : (((windowSlots h g (r+h*y) z).filter (fun j => j%h=r)).card) =
      (windowSlots 1 g y z).card := by
    apply card_bij (fun j _ => j/h)
    · intro j hj
      simp only [windowSlots,mem_filter,mem_range] at hj ⊢
      have rebuild := Nat.mod_add_div j h
      rw [hj.2] at rebuild
      have lt : h*(j/h)<h*y := by omega
      have congr : r+h*(j/h) ≡ r+h*y [MOD g] := by rw [rebuild]; exact hj.1.2.1
      exact ⟨(Nat.mul_lt_mul_left hh).mp lt,
        (congr.add_left_cancel' r).cancel_left_of_coprime cop.symm, by simpa using hj.1.2.2⟩
    · intro a ha b hb eq
      simp only [mem_filter] at ha hb
      have A := Nat.mod_add_div a h
      have B := Nat.mod_add_div b h
      rw [ha.2,eq] at A
      omega
    · intro v hv
      simp only [windowSlots,mem_filter,mem_range,Nat.div_one] at hv
      have divi : (r+h*v)/h=v := by simp [Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt hr]
      have modu : (r+h*v)%h=r := by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
      refine ⟨r+h*v,?_,divi⟩
      simp only [windowSlots,mem_filter,mem_range,divi,modu,and_true]
      exact ⟨Nat.add_lt_add_left ((Nat.mul_lt_mul_left hh).mpr hv.1) r,
        ((show v ≡ y [MOD g] from hv.2.1).mul_left h).add_left r,hv.2.2⟩
  simpa using eqv.trans (window_card 1 g y z (by decide) hg)

private theorem rounding_slot_sums (n h g r y z : ℕ) (cap : r+h*y ≤ n) :
    (∑ j : Fin n, slotReward h g r j.val y z) = (windowSlots h g (r+h*y) z).card ∧
    (∑ j : Fin n, if j.val%h=r then 0 else slotReward h g r j.val y z) =
      (otherWindow h g r (r+h*y) z).card := by
  let pos := r+h*y
  let Q (j : ℕ) := j<pos ∧ j%g=pos%g ∧ z ≤ j/h
  have card₁ : (range n).filter Q = windowSlots h g pos z := by
    ext j; simp only [windowSlots, mem_filter, mem_range, Q]; omega
  have card₂ : (range n).filter (fun j => Q j ∧ j%h≠r) = otherWindow h g r pos z := by
    ext j; simp only [otherWindow, windowSlots, mem_filter, mem_range, Q]; omega
  constructor
  · change (∑ j : Fin n, if Q j.val then (1:ℝ) else 0) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => if Q j then (1:ℝ) else 0), sum_boole, card₁]
  · have eqv (j : Fin n) : (if j.val%h=r then 0 else slotReward h g r j.val y z) =
        (if Q j.val ∧ j.val%h≠r then (1:ℝ) else 0) := by
      unfold slotReward; dsimp [Q,pos]; split_ifs <;> grind
    simp_rw [eqv]
    rw [Fin.sum_univ_eq_sum_range (fun j => if Q j ∧ j%h≠r then (1:ℝ) else 0), sum_boole, card₂]

private theorem ragged_sandwich (m ell s : ℕ) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1)
    (F : ℕ → ℝ) (mono : ∀ z, F (z+1) ≤ F z) :
    countAverage m t (fun z => F (z+1)) ≤ countAverage (sourceTrialLength m ell s) t F ∧
      countAverage (sourceTrialLength m ell s) t F ≤ countAverage m t F := by
  have bound := countAverage_mono (n:=m) ht mono
  unfold sourceTrialLength
  split_ifs
  · change _ ≤ mean _ _ ∧ mean _ _ ≤ _
    rw [bernoulli_count_succ_mean]
    change _ ≤ (1-t)*countAverage m t F + t*countAverage m t (fun z => F (z+1)) ∧
      (1-t)*countAverage m t F + t*countAverage m t (fun z => F (z+1)) ≤ _
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr bound),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr bound)]
  · exact ⟨bound, le_rfl⟩


private theorem common_other_upper (n h g r y : ℕ) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    nonownerMean n h g r y t ≤ countAverage (n/h) t (fun z => ∑ j : Fin n,
      if j.val%h=r then 0 else slotReward h g r j.val y z) := by
  unfold nonownerMean
  rw [countAverage_sum]
  apply sum_le_sum
  intro j _
  by_cases same : j.val%h=r
  · simp [same, countAverage, mean]
  · simp only [same,ite_false]
    apply (ragged_sandwich _ _ _ _ ht _ _).2
    intro z
    unfold slotReward
    split_ifs <;> grind

private theorem other_window_bounds (h g r y z : ℕ) (hh : 0<h) (hg : 0<g) (hr : r<h)
    (cop : h.Coprime g) :
    let K := ((h:ℝ)-1)/g
    let H := (h:ℝ)/g
    ((otherWindow h g r (r+h*y) z).card:ℝ) ≤ K*((y-z:ℕ):ℝ)+H+1 ∧
    K*((y-z:ℕ):ℝ)-H-1 ≤ (otherWindow h g r (r+h*y) (z+1)).card := by
  let pos := r+h*y
  let W (t : ℕ) := (windowSlots h g pos t).card
  let O (t : ℕ) := (otherWindow h g r pos t).card
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have parts (t : ℕ) : W t = (y-t)/g+O t := by
    have eqv := Finset.card_filter_add_card_filter_not (s:=windowSlots h g pos t) (fun j => j%h=r)
    rw [owner_window_exact _ _ _ _ _ hh hg hr cop] at eqv
    exact eqv.symm
  have fhi (a : ℕ) : a < (a/g+1)*g := by
    have dec := Nat.mod_add_div a g
    have rem := Nat.mod_lt a hg
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a/g) g]; omega
  have lo : ((h:ℝ)*((y-z:ℕ):ℝ)) ≤ ((W (z+1):ℝ)+1)*g+h := by
    have big := fhi (pos-h*(z+1))
    rw [← window_card _ _ _ _ hh hg] at big
    change pos-h*(z+1) < (W (z+1)+1)*g at big
    have B : h*(y-z) ≤ (W (z+1)+1)*g+h := by
      dsimp only [pos] at big
      rw [Nat.mul_add,Nat.mul_one] at big
      rw [Nat.mul_sub]
      omega
    exact_mod_cast B
  have hi := (window_bounds h g r y z hh hg hr).1
  change (W z:ℝ) ≤ _ at hi
  have B := Nat.div_mul_le_self (y-(z+1)) g
  have B' : ((y-(z+1))/g)*g ≤ y-z := by omega
  have BL : (((y-(z+1))/g:ℕ):ℝ)*g ≤ ((y-z:ℕ):ℝ) := by exact_mod_cast B'
  have T : ((y-z:ℕ):ℝ)<((((y-z)/g:ℕ):ℝ)+1)*g := by exact_mod_cast fhi (y-z)
  have parts' (t : ℕ) : (W t:ℝ)=(((y-t)/g:ℕ):ℝ)+(O t:ℝ) := by exact_mod_cast parts t
  rw [parts' z] at hi
  rw [parts' (z+1)] at lo
  change (O z:ℝ) ≤ _ ∧ _ ≤ (O (z+1):ℝ)
  constructor
  · field_simp at hi ⊢
    nlinarith only [hi,T]
  · field_simp
    nlinarith only [lo,BL]

private theorem rounding_nonowner_bounds (n h g r y : ℕ) (t : ℝ) (hh : 0<h) (hg : 0<g)
    (cop : h.Coprime g) (hr : r<h) (cap : r+h*y ≤ n) (ht : 0≤t ∧ t≤1) :
    let H := (h:ℝ)/g
    let K := ((h:ℝ)-1)/g
    K*positiveCount (n/h) t y-H-1 ≤ nonownerMean n h g r y t ∧
    nonownerMean n h g r y t ≤ K*positiveCount (n/h) t y+(H+1) := by
  let H := (h:ℝ)/g
  let K := ((h:ℝ)-1)/g
  have window := common_count_window n h g r y t ht
  have lo := countAverage_mono (n:=n/h) ht (f:=fun z => K*((y-z:ℕ):ℝ)+(-H-1))
    (g:=fun z => ∑ j : Fin n, if j.val%h=r then 0 else slotReward h g r j.val y (z+1))
    (fun z => by rw [(rounding_slot_sums _ _ _ _ _ _ cap).2]; linarith only [(other_window_bounds h g r y z hh hg hr cop).2])
  have hi := countAverage_mono (n:=n/h) ht (f:=fun z => ∑ j : Fin n, if j.val%h=r then 0 else slotReward h g r j.val y z)
    (g:=fun z => K*((y-z:ℕ):ℝ)+(H+1))
    (fun z => by rw [(rounding_slot_sums _ _ _ _ _ _ cap).2]; linarith only [ (other_window_bounds h g r y z hh hg hr cop).1])
  have lower := lo.trans window.1
  have upper := (common_other_upper n h g r y t ht).trans hi
  unfold countAverage at lower upper
  rw [mean_affine _ _ (bernoulliVectorWeight_sum _ _)] at lower upper
  change K*positiveCount (n/h) t y+(-H-1) ≤ _ at lower
  exact ⟨by linarith only [lower], upper⟩


private theorem rounding_tag (n h g : ℕ) (hh : 0<h) (hg : 0<g) (cop : h.Coprime g)
    (i : Fin n) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    let H := (h:ℝ)/g
    let K := ((h:ℝ)-1)/g
    K*(countDifference (n/h) (n/h) t/2)- (2*H+1) ≤ tagSourceMean n h g hh i t ∧
      tagSourceMean n h g hh i t ≤ K*(countDifference (n/h) (n/h) t/2)+(2*H+1) := by
  let H := (h:ℝ)/g
  let K := ((h:ℝ)-1)/g
  let coord := positionChainEquiv n h hh i
  let Y := ownerBitCount coord.2
  let w := sourceCoordinateWeight h (n/h) (n%h) t coord.1
  let F := positiveCount (n/h) t
  have normalized : ∑ z, w z = 1 := sourceCoordinateWeight_sum _ _ _ _ _
  have nonneg := sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht coord.1
  have cond z := rounding_nonowner_bounds n h g coord.1.val (Y z) t hh hg cop coord.1.isLt
    (actual_chain_prefix_lt n h hh coord.1 ⟨Y z,(owner_bit_bounds coord.2 z).2.2⟩).le ht
  have lower := mean_mono' nonneg (f:=fun z => K*F (Y z)+(-H-1))
    (g:=fun z => nonownerMean n h g coord.1.val (Y z) t) (fun z => by
      have ll : K*F (Y z)-H-1 ≤ _ := (cond z).1
      linarith only [ll])
  have upper := mean_mono' nonneg (fun z => (cond z).2)
  rw [mean_affine _ _ normalized] at lower upper
  let P := countDifference (n/h) (n/h) t/2
  have own := owner_positiveCount_bounds h (n/h) (n%h) coord.1 coord.2 t ht
  change P-1 ≤ mean w (fun z => F (Y z)) ∧ mean w (fun z => F (Y z)) ≤ P+1 at own
  change _ ≤ tagSourceMean n h g hh i t at lower
  change tagSourceMean n h g hh i t ≤ K*mean w (fun z => F (Y z))+(H+1) at upper
  have kn : 0≤K := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hh)) (by positivity)
  have kh : K≤H := div_le_div_of_nonneg_right (by linarith) (by positivity)
  change K*P-(2*H+1) ≤ _ ∧ _ ≤ K*P+(2*H+1)
  constructor
  · linarith only [lower, mul_le_mul_of_nonneg_left own.1 kn,kh]
  · linarith only [upper, mul_le_mul_of_nonneg_left own.2 kn,kh]

/-- Uniform finite estimate for all positive coprime gaps, with the exact common-binomial coefficient. -/
theorem uniform_second_coprime_bounds (n h g : ℕ) (hh : 0<h) (hg : 0<g) (cop : h.Coprime g) :
    let H := (h:ℝ)/g
    let K := ((h:ℝ)-1)/g
    let P := integratedDifference (n/h)/2
    let C := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ))
    n*(K*P-(2*H+1)) ≤ C ∧ C ≤ n*(K*P+(2*H+1)) := by
  dsimp only
  let H := (h:ℝ)/g
  let K := ((h:ℝ)-1)/g
  let D := countDifference (n/h) (n/h)
  have Dcont : Continuous D := by
    change Continuous (countDifference (n/h) (n/h))
    unfold countDifference
    simp_rw [countAverage_eq_sum]
    unfold countMass
    fun_prop
  have A (a b : ℝ) :
      (∫ t : ℝ in 0..1, a*(D t/2)+b) = a*(integratedDifference (n/h)/2)+b := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_const]
    · simp [D,integratedDifference]
    · exact (continuous_const.mul (Dcont.div_const _)).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [uniform_second_source_integral n h g hh hg]
  have tag (i : Fin n) := rounding_tag n h g hh hg cop i
  have cont (i : Fin n) : Continuous (tagSourceMean n h g hh i) := by
    simp_rw [show tagSourceMean n h g hh i = fun t =>
      mean (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
        (fun z => (predecessorReward h g i ((omittedBitsSubsetEquiv i) z).val : ℝ)) from
          funext fun t => (tagIntegral_source_mean n h g hh i t).symm]
    exact bernoulli_product_mean_continuous _
  have each (i : Fin n) :
      K*(integratedDifference (n/h)/2)-(2*H+1) ≤ (∫ t : ℝ in 0..1, tagSourceMean n h g hh i t) ∧
      (∫ t : ℝ in 0..1, tagSourceMean n h g hh i t) ≤ K*(integratedDifference (n/h)/2)+(2*H+1) := by
    rw [sub_eq_add_neg (K*_)]
    rw [← A, ← A]
    constructor
    · apply intervalIntegral.integral_mono_on zero_le_one
        (((continuous_const.mul (Dcont.div_const _)).add continuous_const).intervalIntegrable _ _)
        ((cont i).intervalIntegrable _ _)
      intro t ht
      change K*(D t/2)+-((2*H+1)) ≤ _
      rw [← sub_eq_add_neg]
      exact (tag i t ht).1
    · apply intervalIntegral.integral_mono_on zero_le_one ((cont i).intervalIntegrable _ _)
        (((continuous_const.mul (Dcont.div_const _)).add continuous_const).intervalIntegrable _ _)
      intro t ht; exact (tag i t ht).2
  have l := sum_le_sum (s:=univ) (fun i _ => (each i).1)
  have u := sum_le_sum (s:=univ) (fun i _ => (each i).2)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,H,K] using And.intro l u

/-- Coarse finite error used in the off-critical second-pass limit. -/
theorem paper_second_coarse (n h g : ℕ) (hh : 0<h) (hg : 0<g) (cop : h.Coprime g) :
    |uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ)) -
      (n:ℝ)*((h:ℝ)-1)*integratedDifference (n/h)/(2*g)| ≤ 4*n*((g:ℝ)+(h:ℝ)/g) := by
  have b := uniform_second_coprime_bounds n h g hh hg cop
  dsimp only at b
  have gp : (1:ℝ)≤g := by exact_mod_cast hg
  have Hn : 0≤(h:ℝ)/g := by positivity
  have detail : (n:ℝ)*((h:ℝ)-1)*integratedDifference (n/h)/(2*g) =
      n*(((h:ℝ)-1)/g)*(integratedDifference (n/h)/2) := by ring
  rw [detail,abs_le]
  constructor <;> nlinarith only [b.1,b.2,
    mul_nonneg (show (0:ℝ)≤n by positivity) Hn,
    mul_nonneg (show (0:ℝ)≤n by positivity) (sub_nonneg.mpr gp), Nat.cast_nonneg (α:=ℝ) n]

end Shellsort.F09Second
