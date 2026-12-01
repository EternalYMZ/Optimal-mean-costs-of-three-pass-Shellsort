import P01Proofs.HistoricalTable
import P01Proofs.HistoricalCoefficient

noncomputable section
namespace Shellsort.F09.FourPass
open Real

theorem historical_four_bounds :
    (K 1 1 1+c)/sqrt 2 < (59880:ℝ)/100000 ∧
    (942:ℝ)/100000 < kappa-(K 1 1 1+c)/sqrt 2 := by
  have upper := Historical.historical_coefficient.2.2.1
  have rt : (1414213:ℝ)/1000000 ≤ sqrt 2 := le_sqrt_of_sq_le (by norm_num)
  have pi : sqrt π < (1772454:ℝ)/1000000 := (sqrt_lt' (by positivity)).mpr (by linarith only [pi_lt_d20])
  have cb : c < ((1772454:ℝ)/1000000)/8 := div_lt_div_of_pos_right pi (by norm_num)
  have hi : (K 1 1 1+c)/sqrt 2 < (59880:ℝ)/100000 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [upper,rt,cb]
  exact ⟨hi,by linarith only [hi,verified_kappa_precise.1]⟩

end Shellsort.F09.FourPass
end
