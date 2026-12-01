import P01Proofs.LiftError
import P01Proofs.VerifiedMinimum

noncomputable section
namespace Shellsort.F09.FourPass
open Real Finset Filter
open scoped Topology BigOperators

private theorem short_minimizer {d : ℕ} (d2 : 2≤d) (b : Bool) :
    ∀ᶠ n : ℕ in atTop, ∃ w : LegalThreePassPair (maxClass n d (by omega)),
      fixedValue n d b=liftedMean (by omega) b w ∧ w.val.1.val<n/d := by
  have dp : 0<d := by omega
  let N i := max i (16*d)
  have grow : Tendsto N atTop atTop := tendsto_atTop_mono (fun i => le_max_left ..) tendsto_id
  have large i : 4≤N i/d := (Nat.le_div_iff_mul_le dp).mpr (by dsimp [N]; nlinarith only [le_max_right i (16*d)])
  choose w eq using fun i => fixed_attained dp (large i) b
  have limit := fixed_value_limit grow d2 b
  let B := |coefficient d|+1
  have bp : 0<B := by dsimp [B]; positivity
  have budget : ∀ᶠ i : ℕ in atTop, liftedMean dp b (w i)≤B*sizeScale (N i) := by
    filter_upwards [limit.eventually_lt_const (show coefficient d<B by dsimp [B];linarith [le_abs_self (coefficient d)]),
      grow.eventually_ge_atTop 1] with i cheap ni
    have ns : 0<sizeScale (N i) := by dsimp [sizeScale]; positivity
    exact (eq i).ge.trans ((div_lt_iff₀ ns).mp cheap).le
  have small := eventually_legal_on_short grow dp b w bp budget
  filter_upwards [small,eventually_ge_atTop (16*d)] with i si pi
  let P (k : ℕ) := ∃ v : LegalThreePassPair (maxClass k d dp),
    fixedValue k d b=liftedMean dp b v ∧ v.val.1.val<k/d
  have v : P (N i) := ⟨w i,eq i,si⟩
  exact (congrArg P (show N i=i from max_eq_left pi)).mp v

/-- The optimum among all legal scaled words, at every sufficiently large size,
including lengths that are not multiples of the divisor. -/
theorem verified_four_pass_rate {d : ℕ} (d2 : 2≤d) (b : Bool) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      |fixedValue n d b-coefficient d*sizeScale n|≤C*((n:ℝ)*sqrt (sqrt n)) := by
  have dp : 0<d := by omega
  obtain ⟨a,z,ap,zp,att,_⟩ := verified_global_scale_minimum
  obtain ⟨D,Dp,trial⟩ := Rate.shared_trial 1 (by decide) ap zp
  obtain ⟨B,Bp,lower⟩ := Rate.verified_unrestricted_rate
  let A := max B D
  have an : 0≤A := Bp.le.trans (le_max_left ..)
  refine ⟨A+|kappa|+3*d+1,by positivity,?_⟩
  have mg := quotient_grows (N:=id) tendsto_id dp
  obtain ⟨N,lb⟩ := eventually_atTop.mp lower
  filter_upwards [mg.eventually trial,mg.eventually_ge_atTop (max N 16),short_minimizer d2 b,eventually_ge_atTop 1]
    with n win size opt np
  obtain ⟨v,_,upper⟩ := win
  obtain ⟨w,eq,small⟩ := opt
  let j := lengthAt n d
  have jl (r : Fin d) : n/d≤j r := (class_range n d r).1
  have ju (r : Fin d) : j r≤n/d+1 := (class_range n d r).2
  have pay (u : LegalThreePassPair (maxClass n d dp)) :
      liftedMean dp b u=(∑ r : Fin d, fixedPairMean (j r) u.val.1.val u.val.2.val
        (by have := u.property; omega) (by have := u.property; omega) b)+tailMean n d b := uniform_four_pass ..
  apply sum_to_four_rate np dp b an
  · rw [eq,pay]
    apply add_le_add_left
    apply sum_le_sum
    intro r _
    have rn : 16≤j r := (le_max_right N 16).trans (size.trans (jl r))
    have perm : w.val.1.val<j r := small.trans_le (jl r)
    let u : LegalThreePassPair (j r) := ⟨(⟨w.val.1.val,perm⟩,⟨w.val.2.val,w.property.2.trans perm⟩),w.property⟩
    have cost : threeMinimum (j r) rn b≤fixedPairMean (j r) w.val.1.val w.val.2.val
        (by have := w.property; omega) (by have := w.property; omega) b := by
      cases b
      · exact inf'_le threePassPairMeanShifts (mem_univ u)
      · exact inf'_le threePassPairMeanComparisons (mem_univ u)
    have lo := (abs_le.mp (lb (j r) ((le_max_left N 16).trans (size.trans (jl r))) rn b)).1
    change kappa*sizeScale (j r)-A*((j r:ℝ)*sqrt (sqrt (j r)))≤_
    dsimp only [sizeScale]
    linarith only [lo,cost,mul_le_mul_of_nonneg_right (show B≤A from le_max_left ..)
       (by positivity : 0≤(j r:ℝ)*sqrt (sqrt (j r)))]
  · let u := widen (jl ⟨0,dp⟩) v
    apply (fixed_le dp b u).trans
    rw [pay]
    apply add_le_add_left
    apply sum_le_sum
    intro r _
    have ub := upper (j r) (jl r) (ju r) b
    rw [att] at ub
    have same : fixedPairMean (j r) u.val.1.val u.val.2.val (by have := u.property; omega)
        (by have := u.property; omega) b = pairThreeMean b (widen (jl r) v) := by cases b <;> rfl
    rw [same]
    exact ub.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show D≤A from le_max_right ..) (by positivity)))

end Shellsort.F09.FourPass
end
