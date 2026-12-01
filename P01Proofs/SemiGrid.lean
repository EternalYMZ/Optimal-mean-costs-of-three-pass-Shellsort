import P01Proofs.SpatialGridRate
import Shellsort.F09CertificateAnalysis

noncomputable section
namespace Shellsort.F09.Rate
open Finset Real Set MeasureTheory
open scoped BigOperators

theorem semicircle_grid_error (g : ℕ) (hg : 0<g) :
    |gridMean g (fun x => sqrt (v x))-π/8|≤1/g := by
  rw [←integral_sqrt_v]
  let F := fun x => sqrt (v x)
  let P := fun x : ℝ => F (min x (1/2))
  let Q := fun x : ℝ => -P (1-x)
  let M := F (1/2)
  have fc : Continuous F := by unfold F v;fun_prop
  have pc : Continuous P := fc.comp (continuous_id.min continuous_const)
  have qc : Continuous Q := (pc.comp (continuous_const.sub continuous_id)).neg
  have pm : MonotoneOn P (Set.Icc 0 1) := by
    intro x hx y hy xy
    apply sqrt_le_sqrt
    let i := min x (1/2:ℝ)
    let j := min y (1/2:ℝ)
    have le : i≤j := min_le_min_right _ xy
    have w : 0≤1-i-j := by dsimp [i,j];linarith only [min_le_right x (1/2:ℝ),min_le_right y (1/2:ℝ)]
    change i*(1-i)≤j*(1-j)
    nlinarith only [mul_nonneg (sub_nonneg.mpr le) w]
  have qm : MonotoneOn Q (Set.Icc 0 1) := by
    intro x hx y hy xy
    exact neg_le_neg (pm ⟨by linarith [hy.2],by linarith [hy.1]⟩
      ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith))
  have both (x : ℝ) (_hx : x∈Set.Icc 0 1) : F x = P x-Q x-M := by
    have symm : F (1-x)=F x := by dsimp [F,v];congr 1;ring
    dsimp [P,Q,M]
    by_cases h : x≤1/2
    · rw [min_eq_left h,min_eq_right (by linarith : 1/2≤1-x)]; ring
    · rw [min_eq_right (by linarith : 1/2≤x),min_eq_left (by linarith : 1-x≤1/2),symm];ring
  have span : P 1-P 0 ≤ 1 := by
    have t0 : 0≤P 0 := sqrt_nonneg _
    have bound : P 1≤1 := by
      apply sqrt_le_one.mpr
      norm_num [v]
    linarith
  have spanQ : Q 1-Q 0=P 1-P 0 := by simp [Q]; ring
  have w (i : ℕ) (hi : i∈range g) : (i:ℝ)/g∈Set.Icc 0 1 :=
    ⟨by positivity,(div_le_one (by exact_mod_cast hg : (0:ℝ)<g)).mpr (by exact_mod_cast (mem_range.mp hi).le)⟩
  have grids : gridMean g F=gridMean g P-gridMean g Q-M := by
    unfold gridMean
    rw [sum_congr rfl (fun i hi => both _ (w i hi)),sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  have integrals : (∫ x : ℝ in 0..1, F x) = (∫ x : ℝ in 0..1, P x)-(∫ x : ℝ in 0..1,Q x)-M := by
    rw [intervalIntegral.integral_congr (fun x hx => both x (by simpa using hx)),
      intervalIntegral.integral_sub (f:=fun x => P x-Q x) (g:=fun _ => M) ((pc.sub qc).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub (pc.intervalIntegrable _ _) (qc.intervalIntegrable _ _),
      intervalIntegral.integral_const]; simp
  have p := increasing_grid hg pc pm
  have q := increasing_grid hg qc qm
  rw [spanQ] at q
  have cap := div_le_div_of_nonneg_right span (Nat.cast_nonneg g (α:=ℝ))
  change |gridMean g F-(∫ x : ℝ in 0..1,F x)|≤_
  rw [grids,integrals,abs_le]
  constructor <;> linarith only [p.1,p.2,q.1,q.2,cap]


end Shellsort.F09.Rate
end
