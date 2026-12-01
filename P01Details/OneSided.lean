import P01Details.BernoulliDrift

noncomputable section
namespace Shellsort.JK.FirstError
open Finset
open scoped BigOperators

private theorem observed_upper {n N g ell : ℕ} (hg : 0<g) (hc : (N+1).Coprime g)
    (hl : ell<g) (i : Fin n) :
    observedArc (N+1) g ell i≤referenceArc (N+1) g ell+(if g∣N then 1 else 2 : ℝ) := by
  let h := N+1
  let c := positionChainEquiv n h (Nat.succ_pos N) i
  let k : ℕ := h*ell/g
  let q := (ell:ℝ)/g
  let D : ℝ := if g∣N then 1 else 2
  let f := fun v : ℕ => |(v:ℝ)-(k:ℝ)|
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  have qok : q∈Set.Icc 0 1 := ⟨by dsimp [q]; positivity,(div_le_one gp).mpr (by exact_mod_cast hl.le)⟩
  have bound (t : ℝ) (ht : t∈Set.Icc 0 1) : physicalArcAtThreshold N g ell i t f≤referenceArc h g ell+D := by
    let w := sourceCoordinateWeight h (n/h) (n%h) t c.1
    let p := fun a (s : Fin N) => physicalHitProbability g ell i t (ownerBitCount c.2 a) s
    have each (a) : mean (productWeight (fun j => bernoulliWeight (p a j)))
        (fun z => f (bitCount z)) ≤ referenceArc h g ell+D := by
      have drift : |∑ s,(p a s-q)|≤D := by
        dsimp only [D]
        split_ifs with dv
        · exact DriftBounds.physical_hit_drift_one g ell i _ t ht hg hc hl dv
        · exact physical_hit_drift g ell i _ t ht hg hc hl
      exact (bernoulli_loss_le_drift (p a) (fun j => physicalHitProbability_mem_unit g ell i t ht _ j) qok (k:ℝ)).trans (add_le_add_right drift _)
    have pos := sourceCoordinateWeight_nonneg h (n/h) (n%h) t ht c.1
    have norm := sourceCoordinateWeight_sum h (n/h) (n%h) t c.1
    calc
      _ ≤ mean w (fun _ => referenceArc h g ell+D) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (each a) (pos a)
      _ = _ := mean_const w norm _
  let F := fun b : TaggedSubset i => f (taggedSubsetArcCount h g ell i b.val)
  apply uniform_tagged_mean_le_of_full_bernoulli_bound i F _
  intro t h0 h1
  change mean (bernoulliVectorWeight t n) (fun z => f (taggedSubsetArcCount (N+1) g ell i (fullBitsSubset i z))) ≤ _
  rw [physicalArc_threshold_law]
  exact bound t ⟨h0,h1⟩

/-- The all-length one-sided additive estimates following Theorem A. The
sharper half-budget applies exactly under the stated congruence condition. -/
theorem one_sided_additive {n h g : ℕ} (hh : 0<h) (hg : 0<g) (hc : h.Coprime g) :
    let M := uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))
    M ≤ (n:ℝ)*psi h g+n*(g-1:ℕ) ∧
      (h≡1 [MOD g] → M≤(n:ℝ)*psi h g+n*(g-1:ℕ)/2) := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  let M := uniformAverage (fun p : RankPlacement n =>
    (gapInsertionCost (gapSort (gapSort p (N+1)) g) 1 (by decide):ℝ))
  let D : ℝ := if g∣N then 1 else 2
  have per (i : Fin n) : (∑ ell ∈ (range g).erase 0,(observedArc (N+1) g ell i-referenceArc (N+1) g ell)) ≤ ((g-1:ℕ):ℝ)*D := by
    apply le_trans (sum_le_sum (g:=fun _ => D) (fun ell he => sub_le_iff_le_add.mpr (by
      have h := observed_upper hg hc (mem_range.mp (mem_erase.mp he).2) i
      change _ ≤ referenceArc (N+1) g ell + D at h
      linarith only [h]))) _
    rw [sum_const,card_erase_of_mem (mem_range.mpr hg),card_range,nsmul_eq_mul]
  have total := sum_le_sum (s:=univ) (fun i _ => per i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←two_mul_lastCost_error hh hg hc] at total
  change 2*(M-(n:ℝ)*psi (N+1) g)≤(n:ℝ)*(((g-1:ℕ):ℝ)*D) at total
  have non := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (g-1))
  change M≤_ ∧ (_ → M≤_)
  constructor
  · dsimp only [D] at total;split_ifs at total <;> linarith only [total,non]
  · intro congruence
    have dv : g∣N := by simpa using (Nat.modEq_iff_dvd' (by omega : 1≤N+1)).mp congruence.symm
    rw [show D=1 by simp [D,dv]] at total
    linarith only [total]
end Shellsort.JK.FirstError
end
