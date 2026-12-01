import P01Proofs.HistoricalUpper
import Shellsort.F09CertificateKnots

noncomputable section
namespace Shellsort.F09.Historical
open Real

theorem historical_coefficient :
    K 1 1 1=1/4+c+J 1 ∧ (62525495:ℝ)/100000000<K 1 1 1 ∧
    K 1 1 1<(62526944:ℝ)/100000000 ∧ (1698:ℝ)/100000<K 1 1 1-kappa := by
  have eq : K 1 1 1=1/4+c+J 1 := by simp [K]
  have lb := verifiedQuadratureBounds.j1
  norm_num at lb
  have slo : (1772453850:ℝ)/1000000000<sqrt π := lt_sqrt_of_sq_lt (by linarith only [pi_gt_d20])
  have shi : sqrt π<(1772453851:ℝ)/1000000000 := (sqrt_lt' (by positivity)).mpr (by linarith only [pi_lt_d20])
  have cl : (1772453850:ℝ)/1000000000/8<c := div_lt_div_of_pos_right slo (by norm_num)
  have ch : c<(1772453851:ℝ)/1000000000/8 := div_lt_div_of_pos_right shi (by norm_num)
  rw [eq]
  exact ⟨rfl,by linarith only [lb,cl],by linarith only [J_one_upper,ch],by linarith only [lb,cl,verified_kappa_precise.2]⟩

end Shellsort.F09.Historical
end
