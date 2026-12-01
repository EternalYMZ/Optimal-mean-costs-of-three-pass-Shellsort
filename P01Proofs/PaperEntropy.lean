import P01Proofs.FiniteEntropy
import P01Proofs.InitialFootrule
import Shellsort.AllGapThreePassLower
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Shellsort.FiniteLower
open Real

/-- The integral lower estimate for the logarithm of every positive factorial. -/
theorem log_factorial_lower {n : ℕ} (hn : 0<n) :
    (n:ℝ)*log n-n+1 ≤ log (n.factorial:ℝ) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have sp : 0<(n:ℝ)+1 := by positivity
    have inc := log_le_sub_one_of_pos (div_pos sp np)
    rw [log_div sp.ne' np.ne'] at inc
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul sp.ne' (by positivity)]
    have step : (n:ℝ)*(log ((n:ℝ)+1)-log n) ≤ 1 := by
      have e := mul_le_mul_of_nonneg_left inc np.le
      exact e.trans_eq (by field_simp; ring)
    linarith only [step,ih]

/-- Both lower bounds of the finite-size lemma, for the actual number of
right shifts on every legal three-pass word and uniform permutation. -/
theorem paper_finite_lower {n h g : ℕ} (hn : h<n) (hgh : g<h) (hg : 2≤g) :
    let M := uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g (by omega) (by omega):ℝ))
    ((n:ℝ)+1)/6 ≤ M ∧ (n:ℝ)*(logb 2 n-9/2) < M := by
  let M := uniformAverage (fun p : RankPlacement n =>
    (threePassInsertionCost p h g (by omega) (by omega):ℝ))
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hle : (h:ℝ)≤(n:ℝ)-1 := by
    have : (h:ℝ)+1≤n := by exact_mod_cast hn
    linarith
  have gsmall : (g:ℝ)≤h := by exact_mod_cast hgh.le
  have hone : (1:ℝ)≤h := by exact_mod_cast (show 1≤h by omega)
  have point (p : RankPlacement n) : footrule p ≤ 2*(h:ℝ)*(threePassInsertionCost p h g (by omega) (by omega):ℝ) := by
    let b := gapSort p h
    let c := gapSort b g
    have hz : footrule (Equiv.refl (Fin n))=0 := by simp [footrule,transport]
    have e := footrule_le_wordShiftDistance p [⟨h,by omega⟩,⟨g,by omega⟩,⟨1,by decide⟩]
    simp only [List.map_cons,List.map_nil,sortWord,wordShiftDistance,gapSort_one,hz,Nat.cast_one,one_mul,add_zero,zero_add] at e
    have m := mul_le_mul_of_nonneg_right gsmall (Nat.cast_nonneg (gapInsertionCost b g (by omega)) (α:=ℝ))
    have l := mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg (gapInsertionCost c 1 (by decide)) (α:=ℝ))
    change footrule p ≤ 2*((h:ℝ)*(gapInsertionCost p h (by omega):ℝ)+(g*(gapInsertionCost b g (by omega):ℝ)+(gapInsertionCost c 1 (by decide):ℝ))) at e
    unfold threePassInsertionCost
    push_cast
    change footrule p ≤ 2*(h:ℝ)*((gapInsertionCost p h (by omega):ℝ)+(gapInsertionCost b g (by omega):ℝ)+(gapInsertionCost c 1 (by decide):ℝ))
    linarith only [e,m,l]
  have av := uniformAverage_mono _ _ point
  rw [uniform_initial_footrule (by omega),uniformAverage_const_mul] at av
  change _≤2*(h:ℝ)*M at av
  have mp : 0≤M := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
  have max := mul_le_mul_of_nonneg_right hle mp
  have poss : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have first : ((n:ℝ)+1)/6 ≤ M := by
    apply le_of_mul_le_mul_left (a:=(n:ℝ)-1) _ poss
    nlinarith only [av,max]
  have sec := shift_entropy hn hgh hg
  change logb 2 (n.factorial:ℝ)+(h:ℝ)+g+1-3*n≤M at sec
  have ll := log_factorial_lower (show 0<n by omega)
  have base : (2:ℝ)/3<log 2 := lt_trans (by norm_num) log_two_gt_d9
  have logp : 0<log 2 := log_pos (by norm_num)
  have fac : (n:ℝ)*logb 2 n-3*(n:ℝ)/2 < logb 2 (n.factorial:ℝ) := by
    unfold logb
    apply (lt_div_iff₀ logp).mpr
    have margin := mul_lt_mul_of_pos_left base np
    have e : ((n:ℝ)*(log n/log 2)-3*n/2)*log 2 = n*log n-(3*n/2)*log 2 := by field_simp
    rw [e]
    nlinarith only [margin,ll]
  exact ⟨first,by linarith only [fac,sec,Nat.cast_nonneg h (α:=ℝ),Nat.cast_nonneg g (α:=ℝ)]⟩

end Shellsort.FiniteLower
