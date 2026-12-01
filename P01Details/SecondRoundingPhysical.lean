import P01Details.SecondRounding

noncomputable section
namespace Shellsort.F09Second
open Finset

private theorem addr_le (h s c v z : ℕ) (hs : s<h) (hc : c<h) :
    h*z+c ≤ s+h*v ↔ z+(if s<c then 1 else 0) ≤ v := by
  by_cases sc : s<c <;> simp only [sc,ite_true,ite_false,Nat.add_zero]
  all_goals
    constructor
    · intro H
      by_contra! bad
      first
      | have le := Nat.mul_le_mul_left h (show v≤z by omega)
        omega
      | have le := Nat.mul_le_mul_left h (show v+1≤z by omega)
        rw [Nat.mul_add,Nat.mul_one] at le
        omega
    · intro H
      first
      | have le := Nat.mul_le_mul_left h (show z+1≤v by omega)
        rw [Nat.mul_add,Nat.mul_one] at le
        omega
      | have le := Nat.mul_le_mul_left h (show z≤v by omega)
        omega

private theorem level_fiber (h r y c z : ℕ) (hh : 0<h) (hr : r<h) (hc : c<h) (s : Fin h) :
    (((Ico (h*z+c) (r+h*y)).filter (fun j => j%h=s.val)).card) =
      (y+(if s.val<r then 1 else 0))-(z+(if s.val<c then 1 else 0)) := by
  let l := z+(if s.val<c then 1 else 0)
  let u := y+(if s.val<r then 1 else 0)
  have E : (((Ico (h*z+c) (r+h*y)).filter (fun j => j%h=s.val)).card) = (Ico l u).card := by
    apply card_bij (fun j _ => j/h)
    · intro j hj
      simp only [mem_filter,mem_Ico] at hj ⊢
      have rebuild := Nat.mod_add_div j h
      rw [hj.2] at rebuild
      constructor
      · exact (addr_le _ _ _ _ _ s.isLt hc).mp (by rw [rebuild]; exact hj.1.1)
      · apply lt_of_not_ge
        intro bad
        have above := (addr_le h s.val r (j/h) y s.isLt hr).mpr bad
        omega
    · intro a ha b hb eq
      simp only [mem_filter] at ha hb
      have A := Nat.mod_add_div a h
      have B := Nat.mod_add_div b h
      rw [ha.2,eq] at A
      omega
    · intro v hv
      have divi : (s.val+h*v)/h=v := by simp [Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt s.isLt]
      have modu : (s.val+h*v)%h=s.val := by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s.isLt]
      refine ⟨s.val+h*v,?_,divi⟩
      simp only [mem_filter,mem_Ico,modu,and_true]
      refine ⟨(addr_le _ _ _ _ _ s.isLt hc).mpr (mem_Ico.mp hv).1,?_⟩
      by_contra! bad
      have ub := (addr_le h s.val r v y s.isLt hr).mp (by omega)
      exact (not_le_of_gt (mem_Ico.mp hv).2) ub
  simpa [l,u] using E

/-- Sum of row lengths when an initial group of source chains has received an extra bit. -/
private theorem levels_sum (h r y c z : ℕ) (hh : 0<h) (hr : r<h) (hc : c<h) :
    (∑ s : Fin h, (y+(if s.val<r then 1 else 0)-(z+(if s.val<c then 1 else 0)))) =
      r+h*y-(h*z+c) := by
  let S := Ico (h*z+c) (r+h*y)
  let res (j : ℕ) : Fin h := ⟨j%h,Nat.mod_lt _ hh⟩
  have A := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=res) (fun _ _ => mem_univ _)
  have fx (s : Fin h) : (S.filter (fun j => res j=s)).card =
      y+(if s.val<r then 1 else 0)-(z+(if s.val<c then 1 else 0)) := by
    simpa only [S,res,Fin.ext_iff] using level_fiber h r y c z hh hr hc s
  simp_rw [fx] at A
  simpa [S] using A.symm

private def rowReward (s r y c z : ℕ) : ℝ :=
  if s=r then 0 else ((y+(if s<r then 1 else 0)-(z+(if s<c then 1 else 0)):ℕ):ℝ)

private def coupledSlot (h g r j y c z : ℕ) : ℝ :=
  if j%h=r then 0 else slotReward h g r j y (z+(if j%h<c then 1 else 0))

/-- Subtracting the owner's backward progression costs less than a single modulus in the
scaled count. The common short-chain count and the extra bit are held fixed. -/
private theorem rectangle_rounding (n h g r y c z : ℕ) (hh : 0<h) (hg : 0<g) (hr : r<h)
    (hc : c<h) (cap : r+h*y≤n) (cop : h.Coprime g) :
    |(g:ℝ)*(∑ j : Fin n, coupledSlot h g r j.val y c z) -
       ∑ s : Fin h, rowReward s.val r y c z| ≤ (g:ℝ)-1 := by
  let p := r+h*y
  let a := h*z+c
  let b := z+(if r<c then 1 else 0)
  let W := windowSlots 1 g p a
  let U := W.filter (fun j => j%h=r)
  let V := W.filter (fun j => j%h≠r)
  have uw : U = (windowSlots h g p b).filter (fun j => j%h=r) := by
    ext j
    simp only [U,W,windowSlots,mem_filter,mem_range,Nat.div_one]
    by_cases jr : j%h=r
    · simp only [jr,and_true]
      have rebuild := Nat.mod_add_div j h
      rw [jr] at rebuild
      have eqv : a≤j ↔ b≤j/h := by
        simpa only [a,b, rebuild] using addr_le h r c (j/h) z hr hc
      rw [eqv]
    · simp [jr]
  have sumV : (∑ j : Fin n, coupledSlot h g r j.val y c z)=(V.card:ℝ) := by
    let Q (j : ℕ) := j<p ∧ j%g=p%g ∧ a≤j ∧ j%h≠r
    have sets : (range n).filter Q = V := by
      ext j
      simp only [Q,V,W,windowSlots,mem_filter,mem_range,Nat.div_one]
      dsimp only [p] at *
      omega
    have item (j : Fin n) : coupledSlot h g r j.val y c z = if Q j.val then 1 else 0 := by
      have eqv := addr_le h (j.val%h) c (j.val/h) z (Nat.mod_lt _ hh) hc
      rw [Nat.mod_add_div] at eqv
      simp only [coupledSlot,slotReward,Q,p,a]
      split_ifs <;> grind
    simp_rw [item]
    rw [Fin.sum_univ_eq_sum_range (fun j => if Q j then (1:ℝ) else 0),sum_boole,sets]
  have wc : W.card=(p-a)/g := by simpa [W] using window_card 1 g p a (by decide) hg
  have uc : U.card=(y-b)/g := by rw [uw]; exact owner_window_exact _ _ _ _ _ hh hg hr cop
  have both : U.card+V.card=W.card := card_filter_add_card_filter_not _
  let o : Fin h := ⟨r,hr⟩
  have rs : (∑ s : Fin h, rowReward s.val r y c z)+((y-b:ℕ):ℝ) = ((p-a:ℕ):ℝ) := by
    have single : (∑ s : Fin h, if s=o then ((y-b:ℕ):ℝ) else 0) = ((y-b:ℕ):ℝ) := by simp
    rw [← single,← sum_add_distrib]
    have item (s : Fin h) : rowReward s.val r y c z+(if s=o then ((y-b:ℕ):ℝ) else 0) =
        ((y+(if s.val<r then 1 else 0)-(z+(if s.val<c then 1 else 0)):ℕ):ℝ) := by
      by_cases eqv : s=o
      · subst s; simp [o,rowReward,b]
      · have ne : s.val≠r := fun e => eqv (Fin.ext e)
        simp [rowReward,ne,eqv]
    simp_rw [item]
    exact_mod_cast levels_sum h r y c z hh hr hc
  have pdec := Nat.mod_add_div (p-a) g
  have ydec := Nat.mod_add_div (y-b) g
  have pm := Nat.mod_lt (p-a) hg
  have ym := Nat.mod_lt (y-b) hg
  rw [← wc,← both,Nat.mul_add] at pdec
  rw [← uc] at ydec
  have up : g*V.card+(y-b) ≤ (p-a)+(g-1) := by omega
  have lo : (p-a) ≤ g*V.card+(y-b)+(g-1) := by omega
  have gm : ((g-1:ℕ):ℝ)=(g:ℝ)-1 := by rw [Nat.cast_sub hg,Nat.cast_one]
  have U' : (g:ℝ)*V.card+((y-b:ℕ):ℝ) ≤ ((p-a:ℕ):ℝ)+((g:ℝ)-1) := by rw [← gm]; exact_mod_cast up
  have L' : ((p-a:ℕ):ℝ) ≤ (g:ℝ)*V.card+((y-b:ℕ):ℝ)+((g:ℝ)-1) := by rw [← gm]; exact_mod_cast lo
  rw [sumV,abs_le]
  constructor <;> linarith only [rs,U',L']


private def mixedCuts (m ell : ℕ) (t : ℝ) (F : ℕ → ℕ → ℝ) :=
  (1-t)*countAverage m t (F 0) + t*countAverage m t (F ell)

private theorem ragged_means {ι : Type*} [Fintype ι] (m ell : ℕ) (t : ℝ)
    (label : ι → ℕ) (F : ι → ℕ → ℝ) :
    (∑ i, countAverage (sourceTrialLength m ell (label i)) t (F i)) =
      mixedCuts m ell t (fun c z => ∑ i, F i (z+(if label i<c then 1 else 0))) := by
  unfold mixedCuts
  rw [countAverage_sum,countAverage_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hl : label i<ell
  · simp only [Nat.not_lt_zero,ite_false,Nat.add_zero,hl,ite_true,sourceTrialLength]
    exact bernoulli_count_succ_mean t m (F i)
  · simp only [Nat.not_lt_zero,ite_false,Nat.add_zero,hl,sourceTrialLength]
    ring

private theorem mean_scaled_abs_bound {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (w0 : ∀ i, 0≤w i) (ws : ∑ i, w i=1) (a k : ℝ) (F G : ι → ℝ)
    (bound : ∀ i, |a*F i-G i|≤k) : |a*mean w F-mean w G|≤k := by
  have lin : a*mean w F-mean w G = ∑ i, w i*(a*F i-G i) := by
    simp only [mean,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _; ring
  rw [lin]
  calc
    _ ≤ ∑ i, |w i*(a*F i-G i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i*k := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (w0 i)]
      exact mul_le_mul_of_nonneg_left (bound i) (w0 i)
    _ = k := by rw [← sum_mul,ws,one_mul]

private theorem mixed_scaled_bound (m ell : ℕ) (t : ℝ) (ht : 0≤t ∧ t≤1)
    (a k : ℝ) (F G : ℕ → ℕ → ℝ)
    (hb : ∀ c, (c=0 ∨ c=ell) → ∀ z, |a*F c z-G c z|≤k) :
    |a*mixedCuts m ell t F - mixedCuts m ell t G|≤k := by
  have inner (c : ℕ) (hc : c=0 ∨ c=ell) :
      |a*countAverage m t (F c)-countAverage m t (G c)|≤k :=
    mean_scaled_abs_bound _ (bernoulliVectorWeight_nonneg t ht m) (bernoulliVectorWeight_sum t m)
      a k _ _ (fun z => hb c hc (bitCount z))
  unfold mixedCuts
  rw [show a*((1-t)*countAverage m t (F 0)+t*countAverage m t (F ell)) -
        ((1-t)*countAverage m t (G 0)+t*countAverage m t (G ell)) =
      (1-t)*(a*countAverage m t (F 0)-countAverage m t (G 0))+
      t*(a*countAverage m t (F ell)-countAverage m t (G ell)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_mul,abs_of_nonneg ht.1]
  nlinarith only [mul_le_mul_of_nonneg_left (inner 0 (Or.inl rfl)) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (inner ell (Or.inr rfl)) ht.1]

private def positiveRows (n h r y : ℕ) (t : ℝ) :=
  ∑ s : Fin h, countAverage (sourceTrialLength (n/h) (n%h) s.val) t
    (fun z => if s.val=r then 0 else ((y+(if s.val<r then 1 else 0)-z:ℕ):ℝ))

private theorem ragged_physical_bound (n h g r y : ℕ) (hh : 0<h) (hg : 0<g) (hr : r<h)
    (cap : r+h*y≤n) (cop : h.Coprime g) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    |(g:ℝ)*nonownerMean n h g r y t-positiveRows n h r y t|≤(g:ℝ)-1 := by
  have physical : nonownerMean n h g r y t = mixedCuts (n/h) (n%h) t
      (fun c z => ∑ j : Fin n, coupledSlot h g r j.val y c z) := by
    unfold coupledSlot
    rw [← ragged_means (m:=n/h) (ell:=n%h) (t:=t) (label:=fun j : Fin n => j.val%h)
      (F:=fun j z => if j.val%h=r then 0 else slotReward h g r j.val y z)]
    unfold nonownerMean
    apply sum_congr rfl
    intro j _
    by_cases he : j.val%h=r <;> simp [he,countAverage,mean]
  rw [physical]
  unfold positiveRows
  rw [ragged_means]
  apply mixed_scaled_bound (ht:=ht)
  intro c hc z
  exact rectangle_rounding n h g r y c z hh hg hr (hc.elim (fun e => e ▸ hh)
    (fun e => e ▸ Nat.mod_lt n hh)) cap cop


private theorem owner_count_average (L : ℕ) (o : Fin L) (t : ℝ) (F : ℕ → ℝ) :
    mean (bernoulliVectorWeight t L) (fun z => F (ownerBitCount o z)) =
      F09Second.countAverage (L-1) t F := by
  cases L with
  | zero => exact o.elim0
  | succ L =>
    have W (b : Bool) (z : Fin L → Bool) : bernoulliVectorWeight t (L+1) (o.insertNth b z) =
        bernoulliWeight t b * bernoulliVectorWeight t L z := by
      unfold bernoulliVectorWeight productWeight
      rw [Fin.prod_univ_succAbove _ o]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have C (b : Bool) (z : Fin L → Bool) : ownerBitCount o (o.insertNth b z) = bitCount z := by
      unfold ownerBitCount bitCount
      rw [Fin.sum_univ_succAbove _ o]
      simp [Fin.succAbove_ne]
    calc
      _ = (∑ b : Bool, bernoulliWeight t b) * F09Second.countAverage L t F := by
        unfold F09Second.countAverage mean
        rw [← (Fin.insertNthEquiv (fun _ : Fin (L+1) => Bool) o).sum_comp
          (fun z => bernoulliVectorWeight t (L+1) z * F (ownerBitCount o z))]
        simp only [Fintype.sum_prod_type, Fin.insertNthEquiv_apply, W, C, mul_assoc,
          ← mul_sum, sum_mul]
      _ = _ := by rw [bernoulliWeight_sum,one_mul]; rfl

/-- Positive-part comparison on the actual lengths of the two distinct original chains. -/
def positivePair (m M δ : ℕ) (t : ℝ) :=
  countAverage m t (fun y => countAverage M t (fun z => ((y+δ-z:ℕ):ℝ)))

def positiveTag (n h : ℕ) (i : Fin n) (t : ℝ) :=
  let o := i.val%h
  let L s := sourceTrialLength (n/h) (n%h) s
  ∑ s : Fin h, if s.val=o then 0 else positivePair (L o-1) (L s.val)
    (if s.val<o then 1 else 0) t

theorem positivePair_continuous (m M δ : ℕ) : Continuous (positivePair m M δ) := by
  unfold positivePair
  simp_rw [countAverage_eq_sum]
  unfold countMass
  fun_prop

theorem positiveTag_continuous (n h : ℕ) (i : Fin n) : Continuous (positiveTag n h i) := by
  unfold positiveTag
  apply continuous_finsetSum
  intro s _
  split_ifs <;> first | exact continuous_const | exact positivePair_continuous _ _ _

theorem second_tag_positive (n h g : ℕ) (hh : 0<h) (hg : 0<g) (cop : h.Coprime g)
    (i : Fin n) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    |(g:ℝ)*tagSourceMean n h g hh i t-positiveTag n h i t|≤(g:ℝ)-1 := by
  let co := positionChainEquiv n h hh i
  let W := sourceCoordinateWeight h (n/h) (n%h) t co.1
  let Y := ownerBitCount co.2
  have A := mean_scaled_abs_bound W (sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht co.1)
    (sourceCoordinateWeight_sum _ _ _ _ _) (g:ℝ) ((g:ℝ)-1)
    (fun v => nonownerMean n h g co.1.val (Y v) t) (fun v => positiveRows n h co.1.val (Y v) t)
    (fun v => ragged_physical_bound n h g co.1.val (Y v) hh hg co.1.isLt
      (actual_chain_prefix_lt n h hh co.1 ⟨_,(owner_bit_bounds co.2 v).2.2⟩).le cop t ht)
  have eqv : mean W (fun v => positiveRows n h co.1.val (Y v) t)=positiveTag n h i t := by
    rw [show (mean W (fun v => positiveRows n h co.1.val (Y v) t)) =
      countAverage (sourceTrialLength (n/h) (n%h) co.1.val-1) t (fun y => positiveRows n h co.1.val y t)
      from owner_count_average _ co.2 t (fun y => positiveRows n h co.1.val y t)]
    unfold positiveRows positiveTag
    rw [countAverage_sum]
    apply sum_congr rfl
    intro s _
    change countAverage _ _ (fun y => countAverage _ _ (fun z =>
      if s.val=co.1.val then 0 else ((y+(if s.val<co.1.val then 1 else 0)-z:ℕ):ℝ))) =
      if s.val=co.1.val then 0 else _
    by_cases same : s.val=co.1.val
    · simp [same,countAverage,mean]
    · simp only [same,ite_false]; rfl
  rw [eqv] at A
  exact A

/-- Coprimality bounds the physical rounding by one modular count per pivot, uniformly in n. -/
theorem paper_second_positive_integral (n h g : ℕ) (hh : 0<h) (hg : 0<g) (cop : h.Coprime g) :
    |(g:ℝ)*uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg : ℝ))
       - ∑ i : Fin n, ∫ t : ℝ in 0..1, positiveTag n h i t| ≤ n*((g:ℝ)-1) := by
  have each (i : Fin n) :
      |(g:ℝ)*(∫ t : ℝ in 0..1, tagSourceMean n h g hh i t) -
        (∫ t : ℝ in 0..1, positiveTag n h i t)| ≤ (g:ℝ)-1 := by
    have cont : Continuous (tagSourceMean n h g hh i) := by
      simp_rw [show tagSourceMean n h g hh i = fun t =>
        mean (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
          (fun z => (predecessorReward h g i ((omittedBitsSubsetEquiv i) z).val : ℝ)) from
            funext fun t => (tagIntegral_source_mean n h g hh i t).symm]
      exact bernoulli_product_mean_continuous _
    let F t := (g:ℝ)*tagSourceMean n h g hh i t-positiveTag n h i t
    have int : IntervalIntegrable F MeasureTheory.volume 0 1 :=
      ((continuous_const.mul cont).sub (positiveTag_continuous ..)).intervalIntegrable _ _
    have bounds := fun t (ht : t∈Set.Icc (0:ℝ) 1) => abs_le.mp (second_tag_positive n h g hh hg cop i t ht)
    have L := intervalIntegral.integral_mono_on zero_le_one
      (continuous_const.intervalIntegrable 0 1) int (fun t ht => (bounds t ht).1)
    have U := intervalIntegral.integral_mono_on zero_le_one int
      (continuous_const.intervalIntegrable 0 1) (fun t ht => (bounds t ht).2)
    simp only [intervalIntegral.integral_const,sub_zero,one_smul] at L U
    dsimp only [F] at L U
    have J : IntervalIntegrable (fun t => (g:ℝ)*tagSourceMean n h g hh i t) MeasureTheory.volume 0 1 :=
      (continuous_const.mul cont).intervalIntegrable ..
    rw [intervalIntegral.integral_sub J ((positiveTag_continuous n h i).intervalIntegrable ..),
      intervalIntegral.integral_const_mul] at L U
    exact abs_le.mpr ⟨L,U⟩
  rw [uniform_second_source_integral n h g hh hg,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => each i)

end Shellsort.F09Second
