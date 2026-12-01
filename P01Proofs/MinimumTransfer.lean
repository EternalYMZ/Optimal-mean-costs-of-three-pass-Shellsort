import P01Proofs.SharedTrial

noncomputable section
namespace Shellsort.F09.Rate
open Real FourPass Filter
open scoped Topology

theorem fixed_lower_bound (d : ℕ) (dp : 0<d) {k : ℝ}
    (floor : ∀ a b : ℝ, 0<a → 0<b → k≤K d a b) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (w : LegalThreePassPair n) (t : Bool), divisor w=d →
      k*((n:ℝ)*sqrt n)-C*((n:ℝ)*sqrt (sqrt n))≤pairThreeMean t w := by
  let D := |k|+1
  have Dp : 0<D := by dsimp [D]; positivity
  obtain ⟨C,cp,bound⟩ := budget_window d dp Dp
  refine ⟨C,cp,?_⟩
  intro n w t eq
  have leg := w.property
  have np : 0<n := by have := w.val.1.isLt; omega
  have hp : 0<w.val.1.val := by omega
  have gp : 0<w.val.2.val := by omega
  have a : 0<scaleA w := by dsimp [scaleA]; positivity
  have b : 0<scaleB w := by dsimp [scaleB]; positivity
  have pos : 0≤(n:ℝ)*sqrt n := by positivity
  by_cases budget : pairThreeMean t w≤D*((n:ℝ)*sqrt n)
  · have e := (abs_le.mp (bound w t eq budget)).1
    linarith only [e,mul_le_mul_of_nonneg_right (floor _ _ a b) pos]
  · have dk : k≤D := by dsimp [D]; linarith only [le_abs_self k]
    linarith only [lt_of_not_ge budget,mul_le_mul_of_nonneg_right dk pos,
      show 0≤C*((n:ℝ)*sqrt (sqrt n)) by positivity]

/-- Every fixed-divisor minimizer, including ties. The leading value is specified
by attainment and a global floor for that divisor's continuous coefficient. -/
theorem fixed_minimum_rate (d : ℕ) (dp : 0<d) {a b k : ℝ} (ap : 0<a) (bp : 0<b)
    (att : K d a b=k) (floor : ∀ x y : ℝ, 0<x → 0<y → k≤K d x y) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : LegalThreePassPair n) (t : Bool), divisor w=d →
      (∀ y : LegalThreePassPair n, divisor y=d → pairThreeMean t w≤pairThreeMean t y) →
      |pairThreeMean t w-k*((n:ℝ)*sqrt n)|≤C*((n:ℝ)*sqrt (sqrt n)) := by
  obtain ⟨B,bpos,low⟩ := fixed_lower_bound d dp floor
  obtain ⟨D,dpos,upper⟩ := shared_trial d dp ap bp
  refine ⟨max B D,bpos.trans_le (le_max_left ..),?_⟩
  filter_upwards [upper] with n e
  obtain ⟨v,vd,trial⟩ := e
  intro w t eq best
  have h := trial n le_rfl (Nat.le_succ _) t
  change pairThreeMean t v≤_ at h
  rw [att] at h
  have p : 0≤(n:ℝ)*sqrt (sqrt n) := by positivity
  apply abs_le.mpr
  constructor
  · linarith only [low w t eq,mul_le_mul_of_nonneg_right (le_max_left B D) p]
  · linarith only [best v vd,h,mul_le_mul_of_nonneg_right (le_max_right B D) p]

end Shellsort.F09.Rate
end
