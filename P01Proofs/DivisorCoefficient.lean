import P01Proofs.CoefficientLaw
import Shellsort.F09CertificateKnots
import Shellsort.ModularCut

noncomputable section
namespace Shellsort.F09.FourPass

abbrev coefficient (d : ℝ) : ℝ := Law.coefficient kappa d

theorem strictMono_coefficient : StrictMonoOn coefficient (Set.Ici 2) :=
  Law.strictMono_coefficient verified_kappa_precise.2

theorem unique_minimum {d : ℕ} (hd : 2≤d) :
    coefficient 2 ≤ coefficient d ∧ (coefficient d = coefficient 2 ↔ d = 2) :=
  Law.unique_minimum verified_kappa_precise.2 hd

theorem coefficient_two_bounds :
    0.5867418 < coefficient 2 ∧ coefficient 2 < 0.5867796 ∧
    0.0214796 < kappa - coefficient 2 :=
  Law.coefficient_two_bounds verified_kappa_precise.1 verified_kappa_precise.2

/-- The final insertion in the lifted table starts in exactly the ordinary d-sorted
state, including the case of unequal residue-class sizes. -/
theorem before_final {n : ℕ} (p : RankPlacement n) (d H G : ℕ) :
    gapSort (gapSort (gapSort p (d*H)) (d*G)) d = gapSort p d := by
  exact gapSort_after_divisible_word p [d*H,d*G] (by simp)

end Shellsort.F09.FourPass
end
