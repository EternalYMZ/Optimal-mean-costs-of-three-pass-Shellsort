import Shellsort.OnePassLowerGeometry

noncomputable section
namespace Shellsort.FiniteLower
open Finset
open scoped BigOperators

theorem uniform_coordinate_sum {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (n:ℝ)*uniformAverage (fun p : RankPlacement n => f (p i)) = ∑ j, f j := by
  have same (j : Fin n) : uniformAverage (fun p : RankPlacement n => f (p j)) =
      uniformAverage (fun p : RankPlacement n => f (p i)) := by
    unfold uniformAverage
    congr 1
    let e := Equiv.mulRight (Equiv.swap i j : RankPlacement n)
    have he := Equiv.sum_comp e (fun p : RankPlacement n => f (p i))
    change (∑ p : RankPlacement n, f (p ((Equiv.swap i j) i))) = _ at he
    simpa only [Equiv.swap_apply_left] using he
  calc
    _ = ∑ j : Fin n, uniformAverage (fun p : RankPlacement n => f (p i)) := by simp
    _ = ∑ j : Fin n, uniformAverage (fun p : RankPlacement n => f (p j)) :=
      sum_congr rfl fun j _ => (same j).symm
    _ = uniformAverage (fun p : RankPlacement n => ∑ j, f (p j)) := by
      unfold uniformAverage; rw [sum_comm, sum_div]
    _ = _ := by simp only [Equiv.sum_comp,uniformAverage_const]

private theorem absolute_double_sum (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, |(j.val:ℝ)-i.val|) = (n:ℝ)*((n:ℝ)^2-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc (n:=n) (f:=fun j => _),Fin.val_castSucc,Fin.val_last]
    have le' (i : Fin n) : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    simp only [sub_self,abs_zero,add_zero,
      abs_of_nonneg (sub_nonneg.mpr (le' _)),abs_of_nonpos (sub_nonpos.mpr (le' _)),
      neg_sub, Finset.sum_add_distrib, ih, Finset.sum_sub_distrib,Finset.sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,sum_fin_values_real,Nat.cast_succ]
    ring

theorem uniform_initial_footrule {n : ℕ} (hn : 0<n) :
    uniformAverage (n:=n) footrule = ((n:ℝ)^2-1)/3 := by
  rw [uniformAverage_footrule]
  apply mul_left_cancel₀ (a:=(n:ℝ)) (by positivity)
  rw [Finset.mul_sum]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, |(j.val:ℝ)-i.val| :=
      sum_congr rfl fun i _ => uniform_coordinate_sum i (fun j => |(j.val:ℝ)-i.val|)
    _ = _ := by rw [absolute_double_sum]; ring

end Shellsort.FiniteLower
end
