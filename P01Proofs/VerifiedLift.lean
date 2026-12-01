import P01Proofs.DivisorCoefficient
import P01Proofs.RaggedOptimum
import Shellsort.F09Verified

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology

/-- On every sequence of divisible lengths, every minimizing lifted table
has the claimed leading term, with the two executed cost minima taken separately. -/
theorem verified_divisible_optimum {M : ℕ → ℕ} (grow : Tendsto M atTop atTop)
    (hm : ∀ i, 16 ≤ M i) {d : ℕ} (hd : 2 ≤ d) (b : Bool) (w : ∀ i, LegalThreePassPair (M i))
    (best : ∀ i (v : LegalThreePassPair (M i)), pairFourMean (by omega : 0<d) b (w i) ≤
      pairFourMean (by omega : 0<d) b v) :
    Tendsto (fun i => pairFourMean (by omega : 0<d) b (w i) / (((d*M i:ℕ):ℝ)*Real.sqrt (d*M i:ℕ)))
      atTop (𝓝 (coefficient d)) := by
  have three := verified_three_pass_optimum M hm grow
  have limit : Tendsto (fun i => threeMinimum (M i) (hm i) b / ((M i:ℝ)*Real.sqrt (M i)))
      atTop (𝓝 kappa) := by
    cases b
    · exact three.1
    · exact three.2.1
  have law := divisible_limit_of_three grow hm (by omega : 0<d) b w best limit
  convert law using 2
  dsimp [coefficient, Law.coefficient, finalCoefficient]
  ring

/-- The minimum over all legal lifted words at fixed divisor, along arbitrary growing
lengths. The large-class-only legal tables are included in the minimization. -/
theorem verified_fixed_optimum {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) {d : ℕ} (hd : 2≤d)
    (hn : ∀ i, 16≤N i/d) (b : Bool) (w : ∀ i, LegalThreePassPair (maxClass (N i) d (by omega)))
    (best : ∀ i (v : LegalThreePassPair (maxClass (N i) d (by omega))),
      liftedMean (by omega : 0<d) b (w i) ≤ liftedMean (by omega : 0<d) b v) :
    Tendsto (fun i => liftedMean (by omega : 0<d) b (w i)/sizeScale (N i)) atTop (𝓝 (coefficient d)) := by
  obtain ⟨a,z,ha,hz,hK,_⟩ := verified_global_scale_minimum
  have base (J : ℕ → ℕ) (hj : ∀ i, 16≤J i) (jg : Tendsto J atTop atTop) :
      Tendsto (fun i => threeMinimum (J i) (hj i) b / sizeScale (J i)) atTop (𝓝 kappa) := by
    have t := verified_three_pass_optimum J hj jg
    cases b
    · exact t.1
    · exact t.2.1
  have law := ragged_optimum_of_three grow (by omega : 0<d) hn b w best ⟨a,z,ha,hz,hK⟩ base
  convert law using 2
  dsimp [coefficient, Law.coefficient, finalCoefficient]
  ring

end Shellsort.F09.FourPass
end
