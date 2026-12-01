import P01Proofs.ClassErrors
import P01Proofs.GlobalLift

noncomputable section
namespace Shellsort.F09.FourPass
open Real Finset
open scoped BigOperators

/-- Convert two bounds on the sum of quotient means into one four-pass
additive estimate, including unequal residue classes and the real closing pass. -/
theorem sum_to_four_rate {n d : ℕ} (np : 0<n) (hd : 0<d) (b : Bool) {Y A : ℝ} (an : 0≤A)
    (low : (∑ r : Fin d, let j := lengthAt n d r
             kappa*sizeScale j - A*((j:ℝ)*sqrt (sqrt j))) + tailMean n d b ≤ Y)
    (high : Y ≤ (∑ r : Fin d, let j := lengthAt n d r
             kappa*sizeScale j + A*((j:ℝ)*sqrt (sqrt j))) + tailMean n d b) :
    |Y-coefficient d*sizeScale n|≤(A+|kappa|+3*d+1)*((n:ℝ)*sqrt (sqrt n)) := by
  let j := lengthAt n d
  let S := ∑ r : Fin d, sizeScale (j r)
  let E := ∑ r : Fin d, ((j r):ℝ)*sqrt (sqrt (j r))
  change (∑ r : Fin d, (kappa*sizeScale (j r) - A*((j r:ℝ)*sqrt (sqrt (j r))))) + _ ≤Y at low
  change Y≤(∑ r : Fin d, (kappa*sizeScale (j r) + A*((j r:ℝ)*sqrt (sqrt (j r))))) + _ at high
  rw [sum_sub_distrib,←mul_sum,←mul_sum] at low
  rw [sum_add_distrib,←mul_sum,←mul_sum] at high
  change kappa*S-A*E+_≤Y at low
  change Y≤kappa*S+A*E+_ at high
  have tail : |tailMean n d b-finalCoefficient d*sizeScale n|≤(3*(d:ℝ)+1)*n := by
    have f := final_pass_error n d hd
    cases b
    · exact f.1.trans (by nlinarith only [Nat.cast_nonneg (α:=ℝ) n])
    · exact f.2
  have align : |kappa*S-kappa*(sizeScale n/sqrt d)|≤|kappa| * n := by
    rw [←mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (class_scales_error n d hd) (abs_nonneg kappa)
  have cap := mul_le_mul_of_nonneg_left (class_remainder_sum n d hd) an
  change A*E≤_ at cap
  have nr : (1:ℝ)≤n := by exact_mod_cast np
  have vr : (1:ℝ)≤sqrt (sqrt (n:ℝ)) := one_le_sqrt.mpr (one_le_sqrt.mpr nr)
  have inflate : (n:ℝ)≤(n:ℝ)*sqrt (sqrt n) := by simpa using mul_le_mul_of_nonneg_left vr (Nat.cast_nonneg (α:=ℝ) n)
  have lhs : coefficient d*sizeScale n=kappa*(sizeScale n/sqrt d)+finalCoefficient d*sizeScale n := by
    dsimp only [coefficient,Law.coefficient,finalCoefficient]
    ring
  have extra := mul_le_mul_of_nonneg_left inflate (show 0≤|kappa|+3*(d:ℝ)+1 by positivity)
  rw [lhs,abs_le]
  constructor <;> linarith only [cap,low,high,(abs_le.mp align).1,(abs_le.mp align).2,(abs_le.mp tail).1,(abs_le.mp tail).2,extra]

end Shellsort.F09.FourPass
end
