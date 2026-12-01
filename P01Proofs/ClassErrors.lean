import P01Proofs.PreliminaryPasses
import P01Proofs.LiftBudget

noncomputable section
namespace Shellsort.F09.FourPass
open Real Finset
open scoped BigOperators

private theorem lengths_sum (n d : ℕ) (hd : 0<d) : (∑ r : Fin d, lengthAt n d r)=n := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using (Fintype.card_congr (positionChainEquiv n d hd)).symm

theorem class_scales_error (n d : ℕ) (hd : 0<d) :
    |(∑ r : Fin d, sizeScale (lengthAt n d r))-sizeScale n/sqrt d|≤n := by
  let j := lengthAt n d
  have sum : (∑ r : Fin d, (j r:ℝ))=n := by exact_mod_cast lengths_sum n d hd
  have floor := Rate.sqrt_source_length (n:=n) hd
  have root (r : Fin d) : |sqrt (j r:ℝ)-sqrt n/sqrt d|≤1 := by
    obtain ⟨lo,hi⟩ := class_range n d r
    have l := sqrt_le_sqrt (show ((n/d:ℕ):ℝ)≤j r by exact_mod_cast lo)
    have u := sqrt_le_sqrt (show (j r:ℝ)≤(n/d:ℕ)+1 by exact_mod_cast hi)
    have cap : sqrt (((n/d:ℕ):ℝ)+1) ≤ sqrt (n/d:ℕ)+1 := by
      apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
      nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n/d)),sqrt_nonneg ((n/d:ℕ):ℝ)]
    apply abs_le.mpr
    constructor <;> linarith only [l,u,cap,floor.1,floor.2]
  have eq : sizeScale n/sqrt d = ∑ r : Fin d, (j r:ℝ)*(sqrt n/sqrt d) := by
    rw [←sum_mul,sum]; dsimp [sizeScale]; ring
  change |(∑ r : Fin d, sizeScale (j r))-sizeScale n/sqrt d|≤(n:ℝ)
  rw [eq,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply LE.le.trans _ sum.le
  apply sum_le_sum
  intro r _
  change |(j r:ℝ)*sqrt (j r)-(j r:ℝ)*(sqrt n/sqrt d)|≤j r
  rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (root r) (Nat.cast_nonneg (α:=ℝ) (j r))

theorem class_remainder_sum (n d : ℕ) (hd : 0<d) :
    (∑ r : Fin d, ((lengthAt n d r):ℝ)*sqrt (sqrt (lengthAt n d r)))≤(n:ℝ)*sqrt (sqrt n) := by
  let j := lengthAt n d
  have sum : (∑ r : Fin d, (j r:ℝ))=n := by exact_mod_cast lengths_sum n d hd
  calc
    _ ≤ ∑ r : Fin d, (j r:ℝ)*sqrt (sqrt n) := by
      apply sum_le_sum
      intro r _
      have ub := (single_le_sum (f:=j) (fun i _ => Nat.zero_le _) (mem_univ r)).trans_eq (lengths_sum n d hd)
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt (by exact_mod_cast ub))) (Nat.cast_nonneg (j r))
    _ = _ := by rw [←sum_mul,sum]

end Shellsort.F09.FourPass
end
