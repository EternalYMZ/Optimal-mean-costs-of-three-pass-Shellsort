import P01Proofs.ResidueChart

noncomputable section
namespace Shellsort.F09.FourPass
open scoped BigOperators

private def rename {α β : Type*} (e : α → β) (z : ComparedInsertion α) : ComparedInsertion β :=
  ⟨z.output.map e, z.shifts, z.comparisons⟩

private theorem insert_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (a : α) (l : List α) :
    insertCompared (e a) (l.map e) = rename e (insertCompared a l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases h : a<b <;> simp [insertCompared, rename, e.lt_iff_lt, h, ih]

private theorem execute_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (l : List α) :
    insertionComparedBack (l.map e) = rename e (insertionComparedBack l) := by
  induction l using List.reverseRecOn with
  | nil => simp [insertionComparedBack_nil, rename]
  | append_singleton l a ih =>
    simp [List.map_append, insertionComparedBack_append, ih, rename, insert_map]

def listCost {α : Type*} [LinearOrder α] (comparisons : Bool) (l : List α) : ℕ :=
  if comparisons then (insertionComparedExecution l).comparisons else (insertionExecution l).2

theorem cost_map {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ↪o β)
    (b : Bool) (l : List α) : listCost b (l.map e) = listCost b l := by
  cases b <;> simp [listCost, ← insertionComparedExecution_shifts, insertionComparedExecution,
    execute_map, rename]

def passCost {n : ℕ} (b : Bool) (p : RankPlacement n) (k : ℕ) (hk : 0<k) : ℕ :=
  if b then gapComparisonCost p k hk else gapInsertionCost p k hk

theorem passCost_chains {n : ℕ} (b : Bool) (p : RankPlacement n) (k : ℕ) (hk : 0<k) :
    passCost b p k hk = ∑ s : Fin k, listCost b (List.ofFn (chainKeys p k hk s)) := by
  cases b <;> rfl

theorem local_keys {n d k : ℕ} (hd : 0<d) (hk : 0<k) (r : Fin d) (s : Fin k)
    (p : RankPlacement n) (R : Fin (lengthAt n d r) ↪o Fin n) (q : RankPlacement (lengthAt n d r))
    (chart : ∀ x, p (R x) = classSlot n hd r (q x)) :
    List.ofFn (chainKeys p (d*k) (mul_pos hd hk) (chainLabel r s)) =
      (List.ofFn (chainKeys q k hk s)).map R := by
  apply List.ext_getElem
  · simpa using scaled_length (n:=n) hd hk r s
  · intro i h j
    simp only [List.getElem_ofFn, List.getElem_map, chainKeys]
    apply p.injective
    rw [p.apply_symm_apply, chart, q.apply_symm_apply]
    apply Fin.ext
    change r.val+d*s.val+d*k*i = r.val+d*(s.val+k*i)
    ring

/-- Every physical scaled insertion chain is a local insertion chain, with an
order-preserving change of rank labels. This preserves both executed counters. -/
theorem passCost_split {n d k : ℕ} (hd : 0<d) (hk : 0<k) (b : Bool)
    (p : RankPlacement n) (R : (r : Fin d) → Fin (lengthAt n d r) ↪o Fin n)
    (q : (r : Fin d) → RankPlacement (lengthAt n d r))
    (chart : ∀ r x, p (R r x) = classSlot n hd r (q r x)) :
    passCost b p (d*k) (mul_pos hd hk) = ∑ r, passCost b (q r) k hk := by
  simp_rw [passCost_chains]
  rw [← (chainLabels (k:=k) hd).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  change listCost b (List.ofFn (chainKeys p (d*k) _ (chainLabel r s))) = _
  rw [local_keys hd hk r s p (R r) (q r) (chart r), cost_map]

def threeCost {n : ℕ} (b : Bool) (p : RankPlacement n) (H G : ℕ) (hH : 0<H) (hG : 0<G) : ℕ :=
  passCost b p H hH + passCost b (gapSort p H) G hG +
    passCost b (gapSort (gapSort p H) G) 1 (by decide)

/-- The first three costs in the lifted word decompose pointwise, even at unequal class sizes. -/
theorem prefix_split {n d H G : ℕ} (hd : 0<d) (hH : 0<H) (hG : 0<G)
    (b : Bool) (p : RankPlacement n) (R : (r : Fin d) → Fin (lengthAt n d r) ↪o Fin n)
    (q : (r : Fin d) → RankPlacement (lengthAt n d r))
    (chart : ∀ r x, p (R r x) = classSlot n hd r (q r x)) :
    passCost b p (d*H) (mul_pos hd hH) + passCost b (gapSort p (d*H)) (d*G) (mul_pos hd hG) +
      passCost b (gapSort (gapSort p (d*H)) (d*G)) d hd = ∑ r, threeCost b (q r) H G hH hG := by
  have c₁ r := sort_on_residue hd r H p (R r) (q r) (chart r)
  have c₂ r := sort_on_residue hd r G _ (R r) _ (c₁ r)
  have l := passCost_split hd (k:=1) (by decide) b _ R _ c₂
  simp only [Nat.mul_one] at l
  simp only [threeCost, Finset.sum_add_distrib]
  rw [passCost_split hd hH b p R q chart, passCost_split hd hG b _ R _ c₁, l]

end Shellsort.F09.FourPass
end
