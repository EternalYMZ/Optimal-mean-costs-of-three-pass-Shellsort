import P01Proofs.PhysicalArcLower
import ReviewJK.ArcAssembly

noncomputable section
namespace Shellsort.FiniteLower
open Finset
open scoped BigOperators

private theorem sum_dist (g : ℕ) :
    ∑ j ∈ range g, min j (g-j) = (g/2)*(g-g/2) := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    obtain _|_ | g := g
    · decide
    · decide
    have small := ih g (by omega)
    have term (j : ℕ) (hj : j ∈ range (g+1)) :
        min (j+1) (g+2-(j+1)) = min j (g-j)+1 := by
      have := mem_range.mp hj; omega
    rw [sum_range_succ' (f:=fun j => min j (g+2-j))]
    simp only [Nat.zero_min,Nat.add_zero]
    rw [sum_congr rfl term,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
      sum_range_succ,small,Nat.sub_self,Nat.min_zero,Nat.add_zero]
    have a : (g+2)/2=g/2+1 := by omega
    have b : g+2-(g+2)/2=(g-g/2)+1 := by omega
    change _ = (g+2)/2*(g+2-(g+2)/2)
    rw [a,show g+2-(g/2+1)=g-g/2+1 by omega]
    have c : g=g/2+(g-g/2) := by omega
    nlinarith

private theorem width_sum {g : ℕ} (hg : 2≤g) {s : ℝ} (hs : 0≤s) :
    (g:ℝ)/(2*Real.sqrt 2)*Real.sqrt (min (g:ℝ) s) ≤
        ∑ j ∈ range g, Real.sqrt (min ((min j (g-j):ℕ):ℝ) s) := by
  let k := g/2
  let l := g-k
  have hk : (0:ℝ)<k := by exact_mod_cast (show 0<k by dsimp [k]; omega)
  have hl : (0:ℝ)≤l := Nat.cast_nonneg _
  have kn : g=2*k ∨ g=2*k+1 := by dsimp [k]; omega
  have rle (j : ℕ) : min j (g-j) ≤ k := by dsimp [k]; omega
  let R := fun j => ((min j (g-j):ℕ):ℝ)
  have each (j : ℕ) : R j*(Real.sqrt (min (k:ℝ) s)/k) ≤ Real.sqrt (min (R j) s) := by
    have r0 : 0≤R j := Nat.cast_nonneg _
    have rk : R j ≤ (k:ℝ) := by dsimp [R]; exact_mod_cast rle j
    have small : R j/k ≤ 1 := (div_le_one hk).mpr rk
    have nat0 : 0≤R j/k := div_nonneg r0 hk.le
    have ll : (R j/k)*((R j/k)*min (k:ℝ) s) ≤ min (R j) s := by
      have hkmin : 0≤min (k:ℝ) s := le_min hk.le hs
      have c := mul_le_mul_of_nonneg_right small hkmin
      rw [one_mul] at c
      have e : (R j/k)*min (k:ℝ) s ≤ R j := by
        calc
          _ ≤ (R j/k)*k := mul_le_mul_of_nonneg_left (min_le_left _ _) nat0
          _ = _ := div_mul_cancel₀ _ hk.ne'
      apply le_min
      · exact (mul_le_mul_of_nonneg_right small (mul_nonneg nat0 hkmin)).trans (by simpa using e)
      · exact (mul_le_mul_of_nonneg_right small (mul_nonneg nat0 hkmin)).trans
          (by simpa using c.trans (min_le_right _ _))
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (le_min r0 hs)]
    calc
      _ = (R j/k)*((R j/k)*(Real.sqrt (min (k:ℝ) s))^2) := by ring
      _ = _ := by rw [Real.sq_sqrt (le_min hk.le hs)]
      _ ≤ _ := ll
  have total := sum_le_sum (s:=range g) (fun j _ => each j)
  rw [←sum_mul,show (∑ j ∈ range g,R j)=(k:ℝ)*l by dsimp [R,k,l]; exact_mod_cast sum_dist g] at total
  apply le_trans _ total
  rw [show (k:ℝ)*l*(Real.sqrt (min (k:ℝ) s)/k)=(l:ℝ)*Real.sqrt (min (k:ℝ) s) by field_simp]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*Real.sqrt 2)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (le_min (Nat.cast_nonneg g) hs),
    Real.sq_sqrt (le_min hk.le hs),Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have form : (g:ℝ)^3 ≤ 8*(l:ℝ)^2*k ∧ (g:ℝ)^2≤8*(l:ℝ)^2 := by
    rcases kn with e|e
    · have a : l=k := by dsimp [l]; omega
      have b : (g:ℝ)=2*k := by exact_mod_cast e
      rw [a,b]; constructor <;> nlinarith [sq_nonneg (k:ℝ)]
    · have a : l=k+1 := by dsimp [l]; omega
      have b : (g:ℝ)=2*k+1 := by exact_mod_cast e
      have lb : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by dsimp [k]; omega)
      rw [a,b]; push_cast; constructor <;> nlinarith [sq_nonneg (k:ℝ)]
  rcases le_total (k:ℝ) s with ek|ek
  · rw [min_eq_left ek]
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_left (g:ℝ) s) (sq_nonneg (g:ℝ)),form.1]
  · rw [min_eq_right ek]
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_right (g:ℝ) s) (sq_nonneg (g:ℝ)),
      mul_le_mul_of_nonneg_right form.2 hs]

theorem last_shifts_sharp {n h g : ℕ} (hhn : h≤n) (hgh : g≤h) (hg : 2≤g) (hc : h.Coprime g) :
    (n:ℝ)*g*Real.sqrt ((h:ℝ)/g*min (g:ℝ) (Real.sqrt (n/h:ℕ)))/(512*Real.sqrt 2) ≤
      uniformAverage (fun p : RankPlacement n =>
        (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ)) := by
  let s := Real.sqrt (n/h:ℕ)
  let b := (h:ℝ)/g
  let X := fun (i : Fin n) ell (p : RankPlacement n) =>
    |(taggedSubsetArcCount h g ell i (tagLowerState p i).val:ℝ) - ((h*ell/g:ℕ):ℝ)|
  have b0 : 0≤b := by dsimp [b]; positivity
  have ss : 0≤s := Real.sqrt_nonneg _
  have per (i : Fin n) (j : ℕ) (hj : j ∈ range g) :
      Real.sqrt b/128*Real.sqrt (min ((min j (g-j):ℕ):ℝ) s) ≤ uniformAverage (X i j) := by
    by_cases z : j=0
    · rw [z]; simp only [Nat.zero_min,Nat.cast_zero,min_eq_left ss, Real.sqrt_zero,mul_zero]
      exact uniformAverage_nonneg _ (fun p => abs_nonneg _)
    · have a := physical_arc_lower hhn hgh hg hc (Nat.pos_of_ne_zero z) (mem_range.mp hj) i ((h*j/g:ℕ):ℝ)
      change Real.sqrt (b*min ((min j (g-j):ℕ):ℝ) s)/128 ≤ _ at a
      rw [Real.sqrt_mul b0] at a
      linarith
  have row (i : Fin n) := sum_le_sum (per i)
  simp only [←mul_sum] at row
  have lower (i : Fin n) := (mul_le_mul_of_nonneg_left (width_sum hg ss) (by positivity : 0≤Real.sqrt b/128)).trans (row i)
  have all := sum_le_sum (s:=univ) (fun i _ => lower i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  have av {α : Type} (S : Finset α) (F : α → RankPlacement n → ℝ) :
      uniformAverage (fun p => ∑ k ∈ S,F k p) = ∑ k ∈ S, uniformAverage (F k) := by
    unfold uniformAverage; rw [sum_comm,sum_div]
  have paid : 2*uniformAverage (fun p : RankPlacement n =>
      (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ)) =
      ∑ i, ∑ j ∈ range g,uniformAverage (X i j) := by
    rw [←uniformAverage_const_mul]
    simp_rw [two_mul_lastCost_eq_sum_taggedArc _ h g (by omega) (by omega) hc]
    rw [av univ (fun i p => ∑ j ∈ range g,X i j p)]; apply sum_congr rfl; intro i _; exact av _ _
  rw [←paid] at all
  change (n:ℝ)*g*Real.sqrt (b*min (g:ℝ) s)/(512*Real.sqrt 2) ≤ _
  rw [Real.sqrt_mul b0]
  calc
    _ = ((n:ℝ)*(Real.sqrt b/128*((g:ℝ)/(2*Real.sqrt 2)*Real.sqrt (min (g:ℝ) s))))/2 := by ring
    _ ≤ _ := by linarith only [all]

end Shellsort.FiniteLower
end
