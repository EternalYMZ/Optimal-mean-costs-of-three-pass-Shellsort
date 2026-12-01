import P01Proofs.VerifiedLift
import P01Proofs.DivisorBudget

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology

/-- The zero convention applies only when there is no such legal word. -/
def fixedValue (n d : ℕ) (b : Bool) : ℝ := by
  classical
  exact if hd : 0<d then
    if ne : (Finset.univ : Finset (LegalThreePassPair (maxClass n d hd))).Nonempty then
      Finset.univ.inf' ne (liftedMean hd b) else 0 else 0

theorem fixed_le {n d : ℕ} (hd : 0<d) (b : Bool) (w : LegalThreePassPair (maxClass n d hd)) :
    fixedValue n d b ≤ liftedMean hd b w := by
  classical
  unfold fixedValue
  simp only [dite_eq_left_of_eq_true (eq_true hd), dite_eq_left_of_eq_true (eq_true (show (Finset.univ : Finset (LegalThreePassPair (maxClass n d hd))).Nonempty from
    ⟨w,Finset.mem_univ _⟩))]
  exact Finset.inf'_le _ (Finset.mem_univ w)

theorem fixed_attained {n d : ℕ} (hd : 0<d) (hm : 4≤n/d) (b : Bool) :
    ∃ w : LegalThreePassPair (maxClass n d hd), fixedValue n d b = liftedMean hd b w := by
  classical
  have large : 4≤maxClass n d hd := hm.trans (class_range n d ⟨0,hd⟩).1
  let w : LegalThreePassPair (maxClass n d hd) :=
    ⟨(⟨3,by omega⟩,⟨2,by omega⟩), by change 2≤2; decide, by change 2<3; decide⟩
  have ne : (Finset.univ : Finset (LegalThreePassPair (maxClass n d hd))).Nonempty := ⟨w,Finset.mem_univ _⟩
  obtain ⟨v,_,e⟩ := Finset.exists_mem_eq_inf' ne (liftedMean hd b)
  exact ⟨v, by simpa [fixedValue, hd, ne] using e⟩

theorem fixed_value_limit {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 2≤d) (b : Bool) :
    Tendsto (fun i => fixedValue (N i) d b /sizeScale (N i)) atTop (𝓝 (coefficient d)) := by
  let J i := max (N i) (16*d)
  have jg : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => le_max_left (N i) (16*d)) grow
  have hj i : 16≤J i/d := (Nat.le_div_iff_mul_le (by omega)).mpr (le_max_right ..)
  choose w eq using fun i => fixed_attained (by omega : 0<d) (show 4≤J i/d by have := hj i; omega) b
  have best i (v : LegalThreePassPair (maxClass (J i) d (by omega))) :
      liftedMean (by omega : 0<d) b (w i) ≤ liftedMean (by omega : 0<d) b v := by
    rw [← eq i]
    exact fixed_le _ b v
  apply (verified_fixed_optimum jg hd hj b w best).congr'
  filter_upwards [grow.eventually_ge_atTop (16*d)] with i hi
  rw [← eq i]
  simp [J, max_eq_left hi]

/-- Any family whose limsup is at most the optimal divisor-two coefficient
eventually uses divisor two. It is enough that its normalized cost eventually
lies below each strict upper bound on f(2). -/
theorem eventually_two_of_budget {N D : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    (hd : ∀ i, 2≤D i) (b : Bool)
    (w : ∀ i, LegalThreePassPair (maxClass (N i) (D i) (by have := hd i; omega)))
    (near : ∀ a : ℝ, coefficient 2<a → ∀ᶠ i in atTop,
      liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i)<a) :
    ∀ᶠ i in atTop, D i=2 := by
  let C := |coefficient 2|+1
  have c2 : coefficient 2<C := by dsimp [C]; linarith [le_abs_self (coefficient 2)]
  let B := ⌈(2048*C)^2⌉₊
  have bounded : ∀ᶠ i in atTop, D i≤B := by
    filter_upwards [near C c2, grow.eventually_ge_atTop 1] with i pay hi
    have np : (0:ℝ)<N i := by exact_mod_cast hi
    exact bounded_divisor (hd i) b (w i)
      ((div_lt_iff₀ (mul_pos np (Real.sqrt_pos.2 np))).mp pay).le
  have gap : coefficient 2 < coefficient 3 :=
    strictMono_coefficient (show (2:ℝ)∈Set.Ici 2 from le_refl (2:ℝ)) (by norm_num : (3:ℝ)∈Set.Ici 2) (by norm_num)
  let cut := (coefficient 2+coefficient 3)/2
  have ccut : coefficient 2<cut := by dsimp [cut]; linarith
  have test : ∀ᶠ i in atTop, ∀ k ∈ Finset.Icc 3 B, cut<fixedValue (N i) k b/sizeScale (N i) := by
    apply (eventually_all_finset _).2
    intro k hk
    have m : 3≤k := (Finset.mem_Icc.mp hk).1
    have r : (3:ℝ)≤k := by exact_mod_cast m
    have sep := strictMono_coefficient.monotoneOn (show (3:ℝ)∈Set.Ici 2 by norm_num)
      (show (k:ℝ)∈Set.Ici 2 by change (2:ℝ)≤k; linarith) r
    exact (fixed_value_limit grow (by omega : 2≤k) b).eventually
      (lt_mem_nhds (show cut<coefficient k by dsimp [cut]; linarith))
  filter_upwards [test,bounded,near cut ccut] with i all cap small
  by_contra ne
  have hi := hd i
  have wrong := all (D i) (Finset.mem_Icc.mpr ⟨by omega,cap⟩)
  have lower := div_le_div_of_nonneg_right (fixed_le (by omega : 0<D i) b (w i))
    (by dsimp [sizeScale]; positivity : 0≤sizeScale (N i))
  linarith

/-- Exact minimizers over every legal divisor and quotient eventually use d=2. -/
theorem verified_free_divisor {N D : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    (hd : ∀ i, 2≤D i) (b : Bool)
    (w : ∀ i, LegalThreePassPair (maxClass (N i) (D i) (by have := hd i; omega)))
    (best : ∀ i k (hk : 2≤k) (v : LegalThreePassPair (maxClass (N i) k (by omega))),
      liftedMean (by have := hd i; omega : 0<D i) b (w i) ≤ liftedMean (by omega : 0<k) b v) :
    (∀ᶠ i in atTop, D i=2) ∧ Tendsto (fun i =>
      liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i)) atTop (𝓝 (coefficient 2)) := by
  have lim := fixed_value_limit grow (d:=2) (by decide) b
  have near : ∀ᶠ i in atTop, liftedMean (by have := hd i; omega : 0<D i) b (w i) ≤ fixedValue (N i) 2 b := by
    filter_upwards [(quotient_grows grow (d:=2) (by decide)).eventually_ge_atTop 4] with i hi
    obtain ⟨v,eq⟩ := fixed_attained (by decide : 0<2) hi b
    rw [eq]
    exact best i 2 (by decide) v
  have two := eventually_two_of_budget grow hd b w (fun a ha => by
    filter_upwards [near, lim.eventually_lt_const ha] with i upper lt
    exact (div_le_div_of_nonneg_right upper (by dsimp [sizeScale]; positivity)).trans_lt lt)
  refine ⟨two,lim.congr' ?_⟩
  filter_upwards [two,near] with i same ub
  have lower := fixed_le (by have := hd i; omega : 0<D i) b (w i)
  conv_lhs at lower => rw [same]
  exact congrArg (fun x : ℝ => x/sizeScale (N i)) (le_antisymm lower ub)

end Shellsort.F09.FourPass
end
