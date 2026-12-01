import P01Proofs.TrialBound
import P01Proofs.GapRecovery
import P01Proofs.LiftBudget

noncomputable section
namespace Shellsort.F09.Rate
open Real FourPass Filter
open scoped Topology

/-- A single table at two adjacent sizes. Rounding above both target shapes
gives the additive recovery estimate required by the ragged residue classes. -/
theorem shared_trial (d : ℕ) (dp : 0<d) {a b : ℝ} (ap : 0<a) (bp : 0<b) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ m : ℕ in atTop, ∃ w : LegalThreePassPair m, divisor w=d ∧
      ∀ j (le : m≤j), j≤m+1 → ∀ k : Bool,
        pairThreeMean k (widen le w)≤K d a b*((j:ℝ)*sqrt j)+C*((j:ℝ)*sqrt (sqrt j)) := by
  let E := b+d*a/b+2*d
  let e := 3*a+2*E
  let f := b+d
  have ep : 0≤E := by dsimp [E]; positivity
  have ep' : 0≤e := by dsimp [e]; positivity
  have fp : 0≤f := by dsimp [f]; positivity
  obtain ⟨C,cp,trial⟩ := nearby_trial_cost d dp ap bp ep' fp
  let s (n : ℕ) := sqrt (n:ℝ)
  let v (n : ℕ) := sqrt (s n)
  have sg : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have vg : Tendsto v atTop atTop := tendsto_sqrt_atTop.comp sg
  refine ⟨C,cp,?_⟩
  filter_upwards [vg.eventually_ge_atTop 1,sg.eventually_gt_atTop (a+e),vg.eventually_ge_atTop (2/b)] with m vu big second
  have vp : 0<v m := by linarith
  have vs j : v j^2=s j := sq_sqrt (sqrt_nonneg _)
  have sm j : s j^2=(j:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have sv : v m≤s m := by nlinarith only [vs m,mul_le_mul_of_nonneg_left vu vp.le]
  obtain ⟨H,G,gp,gh,cop,glo,ghi,hlo,hhi⟩ := upper_gap_recovery d dp ap bp (show 1≤v m+1 by linarith)
  change ((d*H:ℕ):ℝ)≤a*(v m+1)^2+E*(v m+1) at hhi
  have hcap : ((d*H:ℕ):ℝ)≤a*s m+e*v m := by
    dsimp [e]
    nlinarith only [hhi,congrArg (fun z : ℝ => a*z) (vs m),mul_le_mul_of_nonneg_left vu ap.le,mul_le_mul_of_nonneg_left vu ep]
  have gcap : ((d*G:ℕ):ℝ)≤b*v m+f := by dsimp [f]; linarith only [ghi]
  have sp : 0<s m := vp.trans_le sv
  have hsmall : d*H<m := by
    have cap : ((d*H:ℕ):ℝ)<m := by
      nlinarith only [hcap,mul_le_mul_of_nonneg_left sv ep',mul_lt_mul_of_pos_right big sp,sm m]
    exact_mod_cast cap
  have g2 : 2≤d*G := by
    exact_mod_cast (show (2:ℝ)≤((d*G:ℕ):ℝ) by linarith only [glo,(div_le_iff₀ bp).mp second,bp])
  have gh' := Nat.mul_lt_mul_of_pos_left gh dp
  let w : LegalThreePassPair m := ⟨(⟨d*H,hsmall⟩,⟨d*G,gh'.trans hsmall⟩),g2,gh'⟩
  have eq : divisor w=d := by change (d*H).gcd (d*G)=d; rw [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]
  refine ⟨w,eq,?_⟩
  intro j le short k
  have ml : s m≤s j := sqrt_le_sqrt (by exact_mod_cast le)
  have vl : v m≤v j := sqrt_le_sqrt ml
  have ju : (j:ℝ)≤(m:ℝ)+1 := by exact_mod_cast short
  have su : s j≤s m+1 := sqrt_le_iff.mpr ⟨by positivity [sqrt_nonneg (m:ℝ)],by nlinarith only [sm m,ju,sp]⟩
  have vv : v j≤v m+1 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [vs m,su,vp]⟩
  have js := sp.trans_le ml
  have jv := vp.trans_le vl
  apply trial (widen le w) eq _ _ _ _ k
  · change a≤((d*H:ℕ):ℝ)/s j
    apply (le_div_iff₀ js).mpr
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [vs m,su,vp] : s j≤(v m+1)^2) ap.le).trans hlo
  · change ((d*H:ℕ):ℝ)/s j≤a+e/v j
    apply (div_le_iff₀ js).mpr
    have eqj : (a+e/v j)*s j=a*s j+e*v j := by rw [←vs j];field_simp
    rw [eqj]
    exact hcap.trans (add_le_add (mul_le_mul_of_nonneg_left ml ap.le) (mul_le_mul_of_nonneg_left vl ep'))
  · change b≤((d*G:ℕ):ℝ)/v j
    exact (le_div_iff₀ jv).mpr ((mul_le_mul_of_nonneg_left vv bp.le).trans glo)
  · change ((d*G:ℕ):ℝ)/v j≤b+f/v j
    apply (div_le_iff₀ jv).mpr
    rw [add_mul,div_mul_cancel₀ _ jv.ne']
    exact gcap.trans (add_le_add (mul_le_mul_of_nonneg_left vl bp.le) le_rfl)

end Shellsort.F09.Rate
end
