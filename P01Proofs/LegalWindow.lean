import P01Proofs.CompactCost
import P01Proofs.DivisibleLift
import Shellsort.F09OptimalLimit

noncomputable section
namespace Shellsort.F09.Rate
open Real FourPass

theorem legal_window (d : ℕ) (dp : 0<d) {U : ℝ} (up : 1≤U) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (w : LegalThreePassPair n) (b : Bool), divisor w=d →
      1≤scaleA w*U → 1≤scaleB w*U → scaleA w≤U → scaleB w≤U →
      |pairThreeMean b w-K d (scaleA w) (scaleB w)*((n:ℝ)*sqrt n)|≤C*((n:ℝ)*sqrt (sqrt n)) := by
  obtain ⟨C,cp,cost⟩ := compact_cost_bound d dp up
  refine ⟨C,cp,?_⟩
  intro n w b eq al bl au bu
  let h := w.val.1.val
  let g := w.val.2.val
  have gh : g<h := w.property.2
  have hpos : 0<h := by omega
  have gpos : 0<g := by have : 2≤g := w.property.1; omega
  have np : 0<n := hpos.trans w.val.1.isLt
  let H := h/d
  let G := g/d
  have gcd : h.gcd g=d := eq
  have hd : d∣h := gcd ▸ Nat.gcd_dvd_left h g
  have gd : d∣g := gcd ▸ Nat.gcd_dvd_right h g
  have hp : 0<H := Nat.div_pos (Nat.le_of_dvd hpos hd) dp
  have gp : 0<G := Nat.div_pos (Nat.le_of_dvd gpos gd) dp
  have cop : H.Coprime G := by
    dsimp only [H,G]; rw [←gcd]
    exact Nat.coprime_div_gcd_div_gcd (gcd.symm ▸ dp)
  have eh : d*H=h := Nat.mul_div_cancel' hd
  have eg : d*G=g := Nat.mul_div_cancel' gd
  have he : ((d*H:ℕ):ℝ)=scaleA w*sqrt n := by rw [eh]; dsimp only [scaleA,h]; field_simp
  have ge : ((d*G:ℕ):ℝ)=scaleB w*sqrt (sqrt n) := by rw [eg]; dsimp only [scaleB,g]; field_simp
  have e := cost n H G hp gp (Nat.div_le_div_right gh.le) (eh ▸ w.val.1.isLt.le) cop _ _ al bl au bu he ge
  dsimp only at e
  cases b
  · simpa only [pairThreeMean,Bool.false_eq_true,ite_false,threePassPairMeanShifts,eh,eg] using e.1
  · simpa only [pairThreeMean,ite_true,threePassPairMeanComparisons,eh,eg] using e.2

/-- A common normalized cost budget automatically supplies the compact rectangle. -/
theorem budget_window (d : ℕ) (dp : 0<d) {D : ℝ} (Dpos : 0<D) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ} (w : LegalThreePassPair n) (b : Bool), divisor w=d →
      pairThreeMean b w≤D*((n:ℝ)*sqrt n) →
      |pairThreeMean b w-K d (scaleA w) (scaleB w)*((n:ℝ)*sqrt n)|≤C*((n:ℝ)*sqrt (sqrt n)) := by
  obtain ⟨U,up,geom⟩ := threePass_budget_rectangle D Dpos
  obtain ⟨C,cp,cost⟩ := legal_window d dp up
  refine ⟨C,cp,?_⟩
  intro n w b div bound
  have prop := w.property
  have np : 0<n := by have := w.val.1.isLt; omega
  have sp : 0<sqrt (n:ℝ) := by positivity
  have vp : 0<sqrt (sqrt (n:ℝ)) := by positivity
  have low : threePassPairMeanShifts w≤pairThreeMean b w := by
    cases b
    · exact le_rfl
    · exact (uniform_threePassComparisonCost_bounds n w.val.1.val w.val.2.val (by omega) (by omega)).1
  obtain ⟨al,au,bl,bu⟩ := geom n _ _ w.val.1.isLt prop.2 prop.1 ((low.trans bound).trans_eq (by ring))
  apply cost w b div
  · unfold scaleA
    rw [div_mul_eq_mul_div,le_div_iff₀ sp]
    linarith only [al]
  · unfold scaleB
    rw [div_mul_eq_mul_div,le_div_iff₀ vp]
    linarith only [bl]
  · exact (div_le_iff₀ sp).mpr au
  · exact (div_le_iff₀ vp).mpr bu

end Shellsort.F09.Rate
end
