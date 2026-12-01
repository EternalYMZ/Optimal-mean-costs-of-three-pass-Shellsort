import P01Proofs.ShapeClock
import P01Proofs.FinalWindow

noncomputable section
namespace Shellsort.F09.Rate
open Real

/-- The Appendix F bound with the integer heat clock and the paper's error scale. -/
theorem compact_last_floor (d : ℕ) (dp : 0<d) {U : ℝ} (up : 1≤U) :
    ∃ C : ℝ, 0<C ∧ ∀ (n H G : ℕ), 0<H → 0<G → d*H≤n → H.Coprime G →
      ∀ (A B : ℝ), 1≤A*U → 1≤B*U → A≤U → B≤U →
      ((d*H:ℕ):ℝ)=A*sqrt n → ((d*G:ℕ):ℝ)=B*sqrt (sqrt n) →
      let x := ((n/(d*H):ℕ):ℝ)/(G:ℝ)^2
      |uniformAverage (fun p : RankPlacement n =>
        (gapInsertionCost (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H)
        -(J x+((d:ℝ)-1)*L x)|≤C*(1/(G:ℝ)+(G:ℝ)/H) := by
  have ur : 0<U := by linarith
  let l := 1/(2*U^3)
  let M := (d:ℝ)^2*U^3+1
  let C := |windowCoefficient d l M|
  let D := |clockConstant d l M|
  have c0 : 0≤C := abs_nonneg _
  have d0 : 0≤D := abs_nonneg _
  refine ⟨2*C+D+1,by positivity,?_⟩
  intro n H G hp gp hn cop A B al bl au bu he ge
  have ap := pos_of_mul_pos_left (by linarith only [al] : 0<A*U) ur.le
  have bp := pos_of_mul_pos_left (by linarith only [bl] : 0<B*U) ur.le
  have box := rectangle_clock dp hp gp hn ap bp up al bl au bu he ge
  have lp : 0<l := by dsimp [l]; positivity
  have np := (Nat.mul_pos dp hp).trans_le hn
  let x := ((n/(d*H):ℕ):ℝ)/(G:ℝ)^2
  let y := (n:ℝ)/(d*H:ℕ)/(G:ℝ)^2
  let F := fun z => J z+((d:ℝ)-1)*L z
  let S := 1/(G:ℝ)+(G:ℝ)/H
  have S0 : 0≤S := by dsimp [S]; positivity
  have g1 : (1:ℝ)≤G := by exact_mod_cast gp
  have gpos : (0:ℝ)<G := by exact_mod_cast gp
  have hp' : 0<(H:ℝ) := by exact_mod_cast hp
  have sp := sqrt_pos.mpr hp'
  have one : 1/sqrt H≤S := by
    dsimp [S]
    rw [show (H:ℝ)=(sqrt H)^2 from (sq_sqrt hp'.le).symm]
    rw [sqrt_sq sp.le]
    field_simp
    nlinarith only [sq_nonneg ((G:ℝ)-sqrt H),mul_nonneg gpos.le sp.le]
  have phase : phaseScale H G≤2*S := by change S+1/sqrt H≤_;linarith
  have ps : 0≤phaseScale H G := by dsimp [phaseScale]; positivity
  have realB := real_clock_last_error np dp hp gp cop lp box.1 box.2
  let Z := uniformAverage (fun p : RankPlacement n =>
        (gapInsertionCost (gapSort (gapSort p (d*H)) (d*G)) 1 (by decide):ℝ))/((n:ℝ)*G*sqrt H)
  change |Z-F y|≤windowCoefficient d l M*phaseScale H G at realB
  obtain ⟨xy,ub,diff⟩ := floor_heat_clock (n:=n) (Nat.mul_pos dp hp) gp
  have reg := heat_clock_lipschitz dp lp box.1 xy (ub.trans box.2)
  change |F y-F x|≤clockConstant d l M*(y-x) at reg
  have half : 1/(G:ℝ)^2≤S := by
    apply (one_div_le_one_div_of_le gpos (by nlinarith only [mul_le_mul_of_nonneg_right g1 gpos.le])).trans
    exact le_add_of_nonneg_right (by positivity)
  have dy : 0≤y-x := sub_nonneg.mpr xy
  have diff' : y-x≤S := diff.trans half
  have smooth := (mul_le_mul_of_nonneg_right (le_abs_self (clockConstant d l M)) dy).trans
    (mul_le_mul_of_nonneg_left diff' d0)
  have base := realB.trans ((mul_le_mul_of_nonneg_right (le_abs_self (windowCoefficient d l M)) ps).trans
    (mul_le_mul_of_nonneg_left phase c0))
  change |Z-F x|≤(2*C+D+1)*S
  linarith only [abs_sub_le Z (F y) (F x),base,reg.trans smooth,S0]

end Shellsort.F09.Rate
end
