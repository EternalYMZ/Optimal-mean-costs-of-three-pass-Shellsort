import Shellsort.F09PhaseVisitMoments
import Shellsort.OnePassLowerGeometry

/-! Fourth moment of a weighted difference of two independent Bernoulli samples. -/
noncomputable section
namespace Shellsort.FiniteLower
open Finset
open scoped BigOperators

def bits {n : ℕ} (c : Fin n → ℝ) (z : Fin n → Bool) := ∑ i, if z i then c i else 0

private theorem bits_split {n : ℕ} (c : Fin (n+1) → ℝ) (t : ℝ) (F : ℝ → ℝ) :
    mean (bernoulliVectorWeight t (n+1)) (fun z => F (bits c z)) =
    (1-t)*mean (bernoulliVectorWeight t n) (fun z => F (bits (fun i => c i.succ) z)) +
    t*mean (bernoulliVectorWeight t n) (fun z => F (bits (fun i => c i.succ) z+c 0)) := by
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type,Fin.consEquiv_apply,bernoulliVectorWeight_cons,bits,
    Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fintype.sum_bool,bernoulliWeight,ite_true,
    Bool.false_eq_true,ite_false,zero_add,add_comm (c 0),Finset.mul_sum,mul_assoc]
  rw [add_comm]

private def moment {n : ℕ} (c : Fin n → ℝ) (t : ℝ) (F : ℝ → ℝ) :=
  mean (bernoulliVectorWeight t n) fun x => mean (bernoulliVectorWeight t n)
    fun y => F (bits c x-bits c y)

private theorem split_moment {n : ℕ} (c : Fin (n+1) → ℝ) (t : ℝ) (F : ℝ → ℝ) :
    moment c t F = moment (fun i => c i.succ) t (fun x =>
      (1-t)*((1-t)*F x+t*F (x-c 0)) + t*((1-t)*F (x+c 0)+t*F x)) := by
  let tail := fun i : Fin n => c i.succ
  let w := bernoulliVectorWeight t n
  let H := fun a b : ℝ => F (a-b)
  have split (a : ℝ) := bits_split c t (H a)
  change (mean _ (fun x => mean _ (fun y => H (bits c x) (bits c y)))) = _
  simp_rw [split]
  rw [bits_split c t (fun a => (1-t)*mean w (fun y => H a (bits tail y))+
    t*mean w (fun y => H a (bits tail y+c 0)))]
  simp only [moment, H, mean_add, phaseMean_scale,sub_add_eq_sub_sub,add_sub_right_comm,sub_add_cancel,tail,w]

theorem weighted_difference_moments {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    let v := 2*t*(1-t)
    let s := ∑ i, (c i)^2
    moment c t (fun z => z^2) = v*s ∧
    moment c t (fun z => z^4) = 3*v^2*s^2+v*(1-3*v)*∑ i, (c i)^4 := by
  dsimp only
  induction n with
  | zero => simp [moment,bits,mean_const _ (bernoulliVectorWeight_sum t 0)]
  | succ n ih =>
    let v := 2*t*(1-t)
    let b := c 0
    let d := fun i : Fin n => c i.succ
    let S := ∑ i, (d i)^2
    let R := ∑ i, (d i)^4
    obtain ⟨h2,h4⟩ := ih d
    have E2 (x : ℝ) : (1-t)*((1-t)*x^2 + t*(x-b)^2)+t*((1-t)*(x+b)^2+t*x^2) =
        x^2+v*b^2 := by dsimp [v]; ring
    have E4 (x : ℝ) : (1-t)*((1-t)*x^4 + t*(x-b)^4)+t*((1-t)*(x+b)^4+t*x^4) =
        (x^4 + (6*v*b^2)*x^2)+v*b^4 := by dsimp [v]; ring
    have hA (F G : ℝ → ℝ) : moment d t (fun x => F x+G x) = moment d t F+moment d t G := by
      simp only [moment,mean_add]
    have hM (a : ℝ) (F : ℝ → ℝ) : moment d t (fun x => a*F x)= a*moment d t F := by
      simp only [moment,phaseMean_scale]
    have hC (a : ℝ) : moment d t (fun _ => a) = a := by
      simp [moment,mean_const _ (bernoulliVectorWeight_sum t n)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => (c i)^4)]
    change moment c t (fun x => x^2) = v*(b^2+S) ∧
      moment c t (fun x => x^4) = 3*v^2*(b^2+S)^2+v*(1-3*v)*(b^4+R)
    change moment d t (fun z => z^2) = v*S at h2
    change moment d t (fun z => z^4) = 3*v^2*S^2+v*(1-3*v)*R at h4
    constructor
    · rw [split_moment c t (fun x => x^2)]
      change moment d t (fun x => (1-t)*((1-t)*x^2+t*(x-b)^2)+t*((1-t)*(x+b)^2+t*x^2)) = _
      simp only [E2,hA,hC,h2]
      ring
    · rw [split_moment c t (fun x => x^4)]
      change moment d t (fun x => (1-t)*((1-t)*x^4+t*(x-b)^4)+t*((1-t)*(x+b)^4+t*x^4)) = _
      simp only [E4,hA,hM,hC,h4,h2]
      ring

/-- A pointwise conditional lower bound suitable for integration over the
whole pivot threshold interval, including its endpoints. -/
theorem weighted_absolute_lower {n : ℕ} (c : Fin n → ℝ) (r t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    (2*t*(1-t))*Real.sqrt (∑ i, (c i)^2)/(2*Real.sqrt (3/2)) ≤
      mean (bernoulliVectorWeight t n) (fun z => |r+bits c z|) := by
  let v := 2*t*(1-t)
  let S := ∑ i, (c i)^2
  let q := Real.sqrt (3/2) * Real.sqrt S
  let w := bernoulliVectorWeight t n
  have hw := bernoulliVectorWeight_nonneg t ht n
  have h1 := bernoulliVectorWeight_sum t n
  have s0 : 0≤S := sum_nonneg fun _ _ => sq_nonneg _
  have v0 : 0≤v := mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  have v1 : v ≤ 1/2 := by dsimp [v]; nlinarith [sq_nonneg (t-1/2)]
  obtain ⟨m2,m4⟩ := weighted_difference_moments c t
  change moment c t (fun z => z^2) = v*S at m2
  change moment c t (fun z => z^4) = 3*v^2*S^2+v*(1-3*v)*∑ i, (c i)^4 at m4
  have s4 : ∑ i,(c i)^4 ≤ S^2 := by
    convert univ.sum_sq_le_sq_sum_of_nonneg (f:=fun i => (c i)^2) (fun i _ => sq_nonneg _) using 1
    apply sum_congr rfl; intro i _; ring
  have fourth : moment c t (fun z => z^4) ≤ (3/2)*v*S^2 := by
    rw [m4]
    by_cases hz : 0≤1-3*v
    · nlinarith only [mul_le_mul_of_nonneg_left s4 (mul_nonneg v0 hz),mul_nonneg v0 (sq_nonneg S)]
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤∑ i,(c i)^4 by positivity)
          (mul_nonpos_of_nonneg_of_nonpos v0 (le_of_not_ge hz)),
        mul_nonneg (mul_nonneg v0 (sub_nonneg.mpr v1)) (sq_nonneg S)]
  have root : (Real.sqrt (3/2))^2=3/2 := Real.sq_sqrt (by norm_num)
  have rootpos : 0<Real.sqrt (3/2) := by positivity
  have q2 : q^2=(3/2)*S := by rw [show q= _ from rfl,mul_pow,root,Real.sq_sqrt s0]
  have ab0 : 0≤mean w (fun z => |r+bits c z|) := sum_nonneg fun z _ => mul_nonneg (hw z) (abs_nonneg _)
  by_cases zero : S=0
  · change v*Real.sqrt S/(2*Real.sqrt (3/2)) ≤ _
    simpa [zero] using ab0
  have qpos : 0<q := mul_pos rootpos (Real.sqrt_pos.mpr (lt_of_le_of_ne s0 (Ne.symm zero)))
  have point (z : ℝ) : 3*q^2*z^2 ≤ 2*q^3*|z|+z^4 := by
    have h := mul_nonneg (mul_nonneg (abs_nonneg z) (show 0 ≤ |z|+2*q by positivity)) (sq_nonneg (|z|-q))
    have hs := sq_abs z
    nlinarith only [h,congrArg (fun x : ℝ => x^2) hs,congrArg (fun x : ℝ => q^2*x) hs]
  have poly := phaseMean_mono w hw (fun x => phaseMean_mono w hw (fun y => point (bits c x-bits c y)))
  simp only [mean_add,phaseMean_scale] at poly
  change 3*q^2*moment c t (fun z => z^2) ≤ 2*q^3*moment c t abs+moment c t (fun z=>z^4) at poly
  have tri := phaseMean_mono w hw (fun x => phaseMean_mono w hw (fun y =>
    (show |bits c x-bits c y| ≤ |r+bits c x|+|r+bits c y| by
      simpa only [add_sub_add_left_eq_sub] using abs_sub (r+bits c x) (r+bits c y))))
  simp only [mean_add,mean_const w h1] at tri
  change moment c t abs ≤ _ at tri
  rw [m2] at poly
  apply (div_le_iff₀ (mul_pos (by norm_num) rootpos)).mpr
  change v*Real.sqrt S ≤ mean w _*(2*Real.sqrt (3/2))
  apply le_of_mul_le_mul_left (a:=2*q^2*Real.sqrt S) _ (by positivity)
  have sv := Real.sq_sqrt s0
  calc
    _ = 2*q^2*(v*S) := by linear_combination 2*q^2*v*sv
    _ ≤ 2*q^3*moment c t abs := by
      nlinarith only [poly,fourth,congrArg (fun x : ℝ => x*(v*S)) q2]
    _ ≤ 2*q^3*(mean w (fun z => |r+bits c z|)+mean w (fun z => |r+bits c z|)) :=
      mul_le_mul_of_nonneg_left tri (by positivity)
    _ = _ := by dsimp only [q]; ring

end Shellsort.FiniteLower
end
