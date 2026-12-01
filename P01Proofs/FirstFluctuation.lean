import P01Proofs.SymmetricMoments
import P01Proofs.InitialFootrule

noncomputable section
namespace Shellsort.FiniteLower
open Finset
open scoped BigOperators

private theorem coefficient_sharp {n h : ℕ} (hh : 2≤h) (len : 2*h≤n) (i : Fin n) :
    (n:ℝ)*h/3 ≤ ∑ j : Fin n, (firstPassCoefficient h i j)^2 := by
  let L := tagChainLength h i
  have pos : 0<h := by omega
  have hL : 2≤L := by
    have m := (Nat.le_div_iff_mul_le pos).mpr len
    change 2 ≤ (chainPositions n h (i.val%h)).card
    rw [actual_chain_length n h pos ⟨i.val%h,Nat.mod_lt _ pos⟩]
    unfold sourceTrialLength; split <;> omega
  have nxt := tagChainLength_next h pos i
  have hr := Nat.mod_lt i.val pos
  have up : n+1≤h*(L+1) := by dsimp [L]; rw [Nat.mul_add,Nat.mul_one]; omega
  have u : (n:ℝ)+1 ≤ h*((L:ℝ)+1) := by exact_mod_cast up
  have l : (2:ℝ)≤L := by exact_mod_cast hL
  rw [firstPassCoefficient_sq_sum]
  change (n:ℝ)*h/3 ≤ ((L:ℝ)-1)*((h:ℝ)-1)^2+(n-L)
  by_cases h2 : h=2
  · subst h; have nlo : (4:ℝ)≤n := by exact_mod_cast len
    push_cast; linarith
  have hr' : (3:ℝ)≤h := by exact_mod_cast (show 3≤h by omega)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr u),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg h) (by linarith : (0:ℝ)≤2*h-3)) (sub_nonneg.mpr l),hr']

private theorem sharp_tag {n h : ℕ} (hh : 2≤h) (len : 2*h≤n) (i : Fin n) :
    Real.sqrt ((n:ℝ)*h)/(9*Real.sqrt 2) ≤ uniformAverage (fun p : RankPlacement n =>
        |((gapSort p h (p.symm i)).val:ℝ) - ((p.symm i).val:ℝ)|) := by
  let S := ∑ j : Fin n, (firstPassCoefficient h i j)^2
  let r : ℝ := (i.val%h:ℕ)
  let f : TaggedSubset i → ℝ := fun b => |firstPassSubsetDisplacement h i b.val|
  let F := fun z : Fin n → Bool => |firstPassBitDisplacement h i z|
  have full (t : ℝ) :
      mean (bernoulliVectorWeight t n) F =
      mean (productWeight (fun _j : {j : Fin n // j ≠ i} => bernoulliWeight t))
        (fun x => f ((omittedBitsSubsetEquiv i) x)) := by
    rw [← bernoulli_mean_add_dummy]
    unfold F f
    simp_rw [← fullBits_onePass_displacement]
    rfl
  simp_rw [actual_onePass_tag_displacement _ h (by omega) i]
  change _ ≤ uniformAverage (fun p : RankPlacement n => f (tagLowerState p i))
  rw [uniform_tagged_bernoulli_mixture]
  simp_rw [←full]
  let a := Real.sqrt S/(2*Real.sqrt (3/2))
  have point (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      (2*t*(1-t))*a ≤ mean (bernoulliVectorWeight t n) F := by
    simpa only [a,S,F,r,bits,firstPassBitDisplacement,mul_div_assoc] using weighted_absolute_lower (firstPassCoefficient h i) r t ht
  have integ := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ)≤1)
    (f:=fun t => 2*t*(1-t)*a) (by apply Continuous.intervalIntegrable; fun_prop)
    ((bernoulli_product_mean_continuous F).intervalIntegrable _ _) point
  have value : (∫ t : ℝ in 0..1, 2*t*(1-t)*a) = a/3 := by
    have expand (t : ℝ) : 2*t*(1-t)*a = (2*a)*t-(2*a)*t^2 := by ring
    simp_rw [expand]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,integral_pow,integral_id]
    · norm_num; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  apply le_trans _ (value ▸ integ)
  dsimp only [a]
  rw [div_div]
  have nh : Real.sqrt ((n:ℝ)*h) ≤ Real.sqrt 3*Real.sqrt S := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    apply Real.sqrt_le_sqrt
    linarith only [coefficient_sharp hh len i]
  have eq : Real.sqrt (3/2) * Real.sqrt 3 = 3/Real.sqrt 2 := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤3/2),show (3/2:ℝ)*3=9/2 by norm_num,
      Real.sqrt_div (by norm_num : (0:ℝ)≤9)]; norm_num
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (Real.sqrt 3*Real.sqrt S)*(2*Real.sqrt (3/2)*3) := mul_le_mul_of_nonneg_right nh (by positivity)
    _ = Real.sqrt S*(6*(3/Real.sqrt 2)) := by rw [←eq]; ring
    _ = _ := by field_simp; rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring

private theorem initial_transport {n h : ℕ} (hh : 0<h) :
    uniformAverage (n:=n) footrule ≤ uniformAverage (fun p : RankPlacement n => footrule (gapSort p h))+
      2*h*uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh:ℝ)) := by
  have hpt (p : RankPlacement n) := footrule_le_wordShiftDistance p [⟨h,hh⟩]
  rw [←uniformAverage_const_mul,←uniformAverage_add]
  apply uniformAverage_mono
  intro p
  simpa [sortWord,wordShiftDistance,mul_assoc] using hpt p

/-- Uniform lower bound for the actual first checkpoint, with the paper's
constant. The short-chain case compares the initial footrule and the exact
mean transport budget of the first insertion pass. -/
theorem first_footrule_sharp {n h : ℕ} (hn : 16≤n) (hh : 2≤h) (hhn : h≤n) :
    (n:ℝ)*Real.sqrt ((n:ℝ)*h)/(9*Real.sqrt 2) ≤
      uniformAverage (fun p : RankPlacement n => footrule (gapSort p h)) := by
  by_cases len : 2*h≤n
  · rw [uniform_onePass_footrule_by_original_positions]
    apply le_trans _ (sum_le_sum fun i _ => sharp_tag hh len i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (mul_div_assoc ..)
  have hp : 0<h := by omega
  have div : n/h=1 := (Nat.div_eq_of_lt_le (by omega : 1*h≤n) (by omega : n<(1+1)*h))
  have rem : n%h=n-h := by have m := Nat.mod_add_div n h; rw [div,Nat.mul_one] at m; omega
  have tr := initial_transport (n:=n) hp
  rw [uniform_initial_footrule (by omega),uniform_firstPassCost_quotient_remainder n h hp,div,rem] at tr
  push_cast [Nat.cast_sub hhn] at tr
  have nr : (16:ℝ)≤n := by exact_mod_cast hn
  have le' : (h:ℝ)≤n := by exact_mod_cast hhn
  have sqr : Real.sqrt ((n:ℝ)*h) ≤ n := (Real.sqrt_le_left (Nat.cast_nonneg n)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left le' (Nat.cast_nonneg n)])
  have native : (7:ℝ)/5 ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr; norm_num
  have u := mul_le_mul_of_nonneg_left sqr (Nat.cast_nonneg n)
  apply le_trans (div_le_div_of_nonneg_left (by positivity : (0:ℝ)≤n*Real.sqrt ((n:ℝ)*h))
    (by norm_num : (0:ℝ)<9*(7/5)) (mul_le_mul_of_nonneg_left native (by norm_num))) _
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<9*(7/5))).mpr
  nlinarith only [tr,u,sq_nonneg ((n:ℝ)-2*h),mul_nonneg (sub_nonneg.mpr nr) (by linarith : 0≤(n:ℝ)+16)]

private theorem short_integer_check : ∀ n h : Fin 16, 2≤h.val → h.val≤n.val → n.val<2*h.val →
    1+3*h.val*(n.val-h.val) ≤ n.val^2 ∧
    n.val^3*h.val≤18*(n.val^2-(1+3*h.val*(n.val-h.val)))^2 := by decide +kernel

/-- The paper's first-checkpoint constant, including every legal short input. -/
theorem first_footrule_all {n h : ℕ} (hh : 2≤h) (hhn : h≤n) :
    (n:ℝ)*Real.sqrt ((n:ℝ)*h)/(9*Real.sqrt 2) ≤
      uniformAverage (fun p : RankPlacement n => footrule (gapSort p h)) := by
  by_cases large : 16≤n
  · exact first_footrule_sharp large hh hhn
  by_cases len : 2*h≤n
  · rw [uniform_onePass_footrule_by_original_positions]
    apply le_trans _ (sum_le_sum fun i _ => sharp_tag hh len i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (mul_div_assoc ..)
  have hp : 0<h := by omega
  have div : n/h=1 := Nat.div_eq_of_lt_le (by omega : 1*h≤n) (by omega : n<(1+1)*h)
  have rem : n%h=n-h := by have m := Nat.mod_add_div n h; rw [div,Nat.mul_one] at m; omega
  have tr := initial_transport (n:=n) hp
  rw [uniform_initial_footrule (by omega),uniform_firstPassCost_quotient_remainder n h hp,div,rem] at tr
  push_cast [Nat.cast_sub hhn] at tr
  obtain ⟨nz,cap⟩ := short_integer_check ⟨n,by omega⟩ ⟨h,by omega⟩ hh hhn (show n<2*h from lt_of_not_ge len)
  let A := (n:ℝ)^2-(1+3*h*((n:ℝ)-h))
  have an : 0≤A := by
    have z := (show (1+3*h*(n-h):ℕ)≤n^2 from nz)
    have zr := (Nat.cast_le (α:=ℝ)).mpr z
    push_cast [Nat.cast_sub hhn] at zr; dsimp [A]; linarith
  have c : (n:ℝ)^3*h≤18*A^2 := by
    have y := (Nat.cast_le (α:=ℝ)).mpr (show n^3*h≤18*(n^2-(1+3*h*(n-h)))^2 from cap)
    push_cast [Nat.cast_sub (show 1+3*h*(n-h)≤n^2 from nz),Nat.cast_sub hhn] at y
    exact y
  have r : (n:ℝ)*Real.sqrt ((n:ℝ)*h) ≤ (3*Real.sqrt 2)*A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    nlinarith only [c]
  apply (div_le_iff₀ (by positivity)).mpr
  have he : A≤3*uniformAverage (fun p : RankPlacement n => footrule (gapSort p h)) := by dsimp [A];linarith only [tr]
  nlinarith only [r,mul_le_mul_of_nonneg_left he (by positivity : 0≤3*Real.sqrt 2)]

end Shellsort.FiniteLower
end
