import P01Proofs.ResidueCost
import Shellsort.ModularCut
import Shellsort.NaturalComparisonBounds

noncomputable section
namespace Shellsort.F09.FourPass
open scoped BigOperators

/-- Executed cost of a scaled pass on just the chains in one physical residue. -/
def within {n d k : ℕ} (hd : 0<d) (hk : 0<k) (b : Bool) (p : RankPlacement n) (r : Fin d) : ℕ :=
  ∑ s : Fin k, listCost b (List.ofFn (chainKeys p (d*k) (mul_pos hd hk) (chainLabel r s)))

private theorem within_eq {n d k : ℕ} (hd : 0<d) (hk : 0<k) (b : Bool) (p : RankPlacement n)
    (r : Fin d) (R : Fin (lengthAt n d r) ↪o Fin n) (q : RankPlacement (lengthAt n d r))
    (chart : ∀ x, p (R x) = classSlot n hd r (q x)) :
    within hd hk b p r = passCost b q k hk := by
  unfold within
  rw [passCost_chains]
  exact Finset.sum_congr rfl (fun s _ => by rw [local_keys hd hk r s p R q chart, cost_map])

def prefixWithin {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool)
    (p : RankPlacement n) (r : Fin d) : ℕ :=
  within hd hH b p r + within hd hG b (gapSort p (d*H)) r +
    within hd (k:=1) (by decide) b (gapSort (gapSort p (d*H)) (d*G)) r

private theorem prefixWithin_eq {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool)
    (p : RankPlacement n) (r : Fin d) (R : Fin (lengthAt n d r) ↪o Fin n)
    (q : RankPlacement (lengthAt n d r)) (chart : ∀ x, p (R x) = classSlot n hd r (q x)) :
    prefixWithin hd hH hG b p r = threeCost b q H G hH hG := by
  have c₁ := sort_on_residue hd r H p R q chart
  have c₂ := sort_on_residue hd r G _ R _ c₁
  unfold prefixWithin threeCost
  rw [within_eq hd hH b p r R q chart, within_eq hd hG b _ r R _ c₁,
    within_eq hd (k:=1) (by decide) b _ r R _ c₂]

def fourCost {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool)
    (p : RankPlacement n) : ℕ :=
  let p₁ := gapSort p (d*H)
  let p₂ := gapSort p₁ (d*G)
  passCost b p (d*H) (mul_pos hd hH) + passCost b p₁ (d*G) (mul_pos hd hG) +
    passCost b p₂ d hd + passCost b (gapSort p₂ d) 1 (by decide)

theorem fourCost_split {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool)
    (p : RankPlacement n) :
    fourCost hd hH hG b p =
      (∑ r : Fin d, prefixWithin hd hH hG b p r) + passCost b (gapSort p d) 1 (by decide) := by
  choose R q chart using fun r => exists_rank_chart (classSlot n hd r) p
  have last : gapSort (gapSort (gapSort p (d*H)) (d*G)) d = gapSort p d :=
    gapSort_after_divisible_word p [d*H,d*G] (by simp)
  dsimp only [fourCost]
  rw [last, prefix_split hd hH hG b p R q chart]
  simp_rw [fun r => prefixWithin_eq hd hH hG b p r (R r) (q r) (chart r)]

private theorem right_average {n : ℕ} (v : RankPlacement n) (f : RankPlacement n → ℝ) :
    uniformAverage (fun p => f (p.trans v)) = uniformAverage f := by
  unfold uniformAverage
  exact congrArg (fun x : ℝ => x / n.factorial) (Equiv.sum_comp (Equiv.mulLeft v) f)

private theorem left_average {n : ℕ} (q : RankPlacement n) (f : RankPlacement n → ℝ) :
    uniformAverage (fun v => f (q.trans v)) = uniformAverage f := by
  unfold uniformAverage
  exact congrArg (fun x : ℝ => x / n.factorial) (Equiv.sum_comp (Equiv.mulRight q) f)

private theorem exchange_average {n m : ℕ} (f : RankPlacement n → RankPlacement m → ℝ) :
    uniformAverage (fun p => uniformAverage (f p)) =
      uniformAverage (fun q => uniformAverage (fun p => f p q)) := by
  unfold uniformAverage
  simp_rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

/-- Randomizing just the slots of one class preserves a uniform full array and
uniformly permutes its local ranks, including when the class is empty. -/
theorem uniform_residue_cost {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G)
    (b : Bool) (r : Fin d) :
    uniformAverage (fun p : RankPlacement n => (prefixWithin hd hH hG b p r : ℝ)) =
      uniformAverage (fun q : RankPlacement (lengthAt n d r) => (threeCost b q H G hH hG : ℝ)) := by
  classical
  let e := classSlot n hd r
  let localCost (q : RankPlacement (lengthAt n d r)) : ℝ := threeCost b q H G hH hG
  let physicalCost (p : RankPlacement n) : ℝ := prefixWithin hd hH hG b p r
  let mix (p : RankPlacement n) (v : RankPlacement (lengthAt n d r)) :=
    p.trans (v.viaFintypeEmbedding e.toEmbedding)
  have average (p : RankPlacement n) :
      uniformAverage (fun v => physicalCost (mix p v)) = uniformAverage localCost := by
    obtain ⟨R,q,chart⟩ := exists_rank_chart e p
    rw [← left_average q localCost]
    apply congrArg uniformAverage
    funext v
    apply congrArg Nat.cast
    apply prefixWithin_eq hd hH hG b (mix p v) r R (q.trans v)
    intro x
    change v.viaFintypeEmbedding e.toEmbedding (p (R x)) = e (v (q x))
    rw [chart]
    exact v.viaFintypeEmbedding_apply_image e.toEmbedding _
  change uniformAverage physicalCost = uniformAverage localCost
  calc uniformAverage physicalCost = uniformAverage (n:=lengthAt n d r) (fun _ => uniformAverage physicalCost) :=
         (uniformAverage_const _ _).symm
       _ = uniformAverage (fun v => uniformAverage (fun p => physicalCost (mix p v))) := by
         simp only [mix, right_average]
       _ = uniformAverage (fun p => uniformAverage (fun v => physicalCost (mix p v))) :=
         (exchange_average _).symm
       _ = uniformAverage localCost := by simp only [average, uniformAverage_const]

/-- The exact four-pass mean for any positive gaps and all input lengths. The Boolean
selects the executed key-comparison counter or the executed right-shift counter. -/
theorem uniform_four_pass {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G) (b : Bool) :
    uniformAverage (fun p : RankPlacement n => (fourCost hd hH hG b p : ℝ)) =
      (∑ r : Fin d, uniformAverage (fun q : RankPlacement (lengthAt n d r) =>
        (threeCost b q H G hH hG : ℝ))) +
      uniformAverage (fun p : RankPlacement n => (passCost b (gapSort p d) 1 (by decide) : ℝ)) := by
  simp_rw [fourCost_split, Nat.cast_add, Nat.cast_sum]
  rw [uniformAverage_add]
  congr 1
  simp_rw [← uniform_residue_cost hd hH hG b]
  unfold uniformAverage
  rw [Finset.sum_comm, Finset.sum_div]

end Shellsort.F09.FourPass
end
