import P01Proofs.LegalWindow
import P01Proofs.CoefficientRecovery

noncomputable section
namespace Shellsort.F09.Rate
open Real FourPass

theorem nearby_trial_cost (d : ℕ) (dp : 0<d) {a b e f : ℝ} (ap : 0<a) (bp : 0<b)
    (en : 0≤e) (fn : 0≤f) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (w : LegalThreePassPair n), divisor w=d →
      a≤scaleA w → scaleA w≤a+e/sqrt (sqrt n) →
      b≤scaleB w → scaleB w≤b+f/sqrt (sqrt n) →
      ∀ k : Bool, pairThreeMean k w≤K d a b*((n:ℝ)*sqrt n)+C*((n:ℝ)*sqrt (sqrt n)) := by
  let U := max (max (max 1 (1/a)) (1/b)) (max (a+e) (b+f))
  have ua : 1/a≤U := (le_max_right 1 _).trans ((le_max_left ..).trans (le_max_left ..))
  have ub : 1/b≤U := (le_max_right _ _).trans (le_max_left ..)
  have u1 : 1≤U := (le_max_left 1 _).trans ((le_max_left ..).trans (le_max_left ..))
  have ae : a+e≤U := (le_max_left ..).trans (le_max_right ..)
  have bf : b+f≤U := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨D,dpos,bound⟩ := legal_window d dp u1
  let R := recoveryCoefficient d a b e f
  refine ⟨D+|R|,by positivity,?_⟩
  intro n w div al au bl bu k
  have np : 0<n := by have := w.property; have := w.val.1.isLt; omega
  let v := sqrt (sqrt (n:ℝ))
  let s := sqrt (n:ℝ)
  have nr : 1≤(n:ℝ) := by exact_mod_cast np
  have sr : 1≤s := by simpa [s] using sqrt_le_sqrt nr
  have vr : 1≤v := by change 1≤sqrt s; exact one_le_sqrt.mpr sr
  have vp : 0<v := by linarith
  have vs : v^2=s := sq_sqrt (by linarith : 0≤s)
  have non : 0≤U := by linarith
  have wc := bound w k div
    (((div_le_iff₀ ap).mp ua).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right al non))
    (((div_le_iff₀ bp).mp ub).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right bl non))
    (au.trans ((add_le_add le_rfl (div_le_self en vr)).trans ae))
    (bu.trans ((add_le_add le_rfl (div_le_self fn vr)).trans bf))
  have coef := K_upper_recovery dp ap bp vr al au bl bu
  have scale : 0≤(n:ℝ)*s := by dsimp [s]; positivity
  have h := mul_le_mul_of_nonneg_right coef scale
  change _≤(K d a b+R/v)*((n:ℝ)*s) at h
  have eq : (K d a b+R/v)*((n:ℝ)*s)=K d a b*((n:ℝ)*s)+R*((n:ℝ)*v) := by
    rw [add_mul,←vs]; field_simp
  rw [eq] at h
  change _≤K d a b*((n:ℝ)*s)+(D+|R|)*((n:ℝ)*v)
  linarith only [h,(abs_le.mp wc).2,mul_le_mul_of_nonneg_right (le_abs_self R) (mul_nonneg (Nat.cast_nonneg n) vp.le)]

end Shellsort.F09.Rate
end
