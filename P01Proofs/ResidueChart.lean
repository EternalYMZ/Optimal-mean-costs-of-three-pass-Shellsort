import Shellsort.F09ResidueRestriction
import Shellsort.GapComparisonBridge

noncomputable section
namespace Shellsort.F09.FourPass
open scoped BigOperators

abbrev lengthAt (n d : ℕ) (r : Fin d) := sourceTrialLength (n/d) (n%d) r

def classSlot (n : ℕ) {d : ℕ} (hd : 0<d) (r : Fin d) : Fin (lengthAt n d r) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i => (positionChainEquiv n d hd).symm ⟨r,i⟩)
    (fun _ _ hij => (chainPosition_lt_iff n d hd r _ _).mpr hij)

@[simp] theorem classSlot_val (n : ℕ) {d : ℕ} (hd : 0<d) (r : Fin d)
    (i : Fin (lengthAt n d r)) : (classSlot n hd r i).val = r.val+d*i.val := rfl

theorem length_iff {n d v : ℕ} (hd : 0<d) (r : Fin d) :
    v < lengthAt n d r ↔ r.val+d*v < n := by
  refine ⟨fun h => actual_chain_prefix_lt n d hd r ⟨v,h⟩, fun h => ?_⟩
  have t := actual_chain_quotient_lt hd (⟨r.val+d*v,h⟩ : Fin n)
  simpa [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt r.isLt,
    Nat.add_mod, Nat.mod_eq_of_lt r.isLt] using t

private theorem mod_scaled {d k a b : ℕ} (hd : 0<d) (r : ℕ) :
    (r+d*a) % (d*k) = (r+d*b) % (d*k) ↔ a%k=b%k := by
  change Nat.ModEq (d*k) (r+d*a) (r+d*b) ↔ Nat.ModEq k a b
  exact ⟨fun h => Nat.ModEq.mul_left_cancel' hd.ne' (h.add_left_cancel' r),
    fun h => (h.mul_left' d).add_left r⟩

private theorem slot_exists {n d : ℕ} (hd : 0<d) (r : Fin d) (z : Fin n) (hz : z.val%d=r.val) :
    ∃ i, classSlot n hd r i = z := by
  refine ⟨⟨z.val/d, ?_⟩, Fin.ext ?_⟩
  · simpa only [lengthAt, ← hz] using actual_chain_quotient_lt hd z
  · simpa [← hz] using Nat.mod_add_div z.val d

/-- Restricting a scaled pass to any physical residue agrees with sorting the local ranks. -/
theorem sort_on_residue {n d : ℕ} (hd : 0<d) (r : Fin d) (k : ℕ)
    (p : RankPlacement n) (R : Fin (lengthAt n d r) ↪o Fin n) (q : RankPlacement (lengthAt n d r))
    (chart : ∀ x, p (R x) = classSlot n hd r (q x)) (x : Fin (lengthAt n d r)) :
    gapSort p (d*k) (R x) = classSlot n hd r (gapSort q k x) := by
  let e := classSlot n hd r
  let P := gapSort p (d*k)
  have pos (y) : (P (R y)).val%d=r.val := by
    have h := Nat.ModEq.of_dvd (dvd_mul_right d k) (gapSort_preserves_residue p (d*k) (R y))
    simpa [Nat.ModEq, P, chart, Nat.add_mod, Nat.mod_eq_of_lt r.isLt] using h
  choose u hu using fun y => slot_exists hd r (P (R y)) (pos y)
  have ui : Function.Injective u := fun _ _ h => R.injective (P.injective
    ((hu _).symm.trans ((congrArg e h).trans (hu _))))
  let Q : RankPlacement (lengthAt n d r) := Equiv.ofBijective u (Finite.injective_iff_bijective.mp ui)
  have sq (y) : e (Q y) = P (R y) := hu y
  have res (y) : (Q y).val % k = (q y).val % k := by
    apply (mod_scaled hd r.val).mp
    have h := gapSort_preserves_residue p (d*k) (R y)
    rw [chart y, ← sq y] at h
    exact h
  have good : gapSort q k = Q := gapSort_unique q Q k res (by
    intro i j same
    have h : (P (R i)).val % (d*k) = (P (R j)).val % (d*k) := by
      rw [← sq i, ← sq j]
      exact (mod_scaled hd r.val).mpr ((res i).trans (same.trans (res j).symm))
    calc Q i < Q j ↔ e (Q i) < e (Q j) := e.lt_iff_lt.symm
         _ ↔ P (R i) < P (R j) := by rw [sq,sq]
         _ ↔ R i < R j := gapSort_sorted p (d*k) _ _ h
         _ ↔ i < j := R.lt_iff_lt)
  rw [good]
  exact (sq x).symm

def chainLabel {d k : ℕ} (r : Fin d) (s : Fin k) : Fin (d*k) :=
  ⟨r.val+d*s.val, by
    calc r.val+d*s.val < d+d*s.val := Nat.add_lt_add_right r.isLt _
         _ = d*(s.val+1) := by ring
         _ ≤ d*k := Nat.mul_le_mul_left _ s.isLt⟩

def chainLabels {d k : ℕ} (hd : 0<d) : (Fin d × Fin k) ≃ Fin (d*k) where
  toFun u := chainLabel u.1 u.2
  invFun x := (⟨x.val%d, Nat.mod_lt _ hd⟩, ⟨x.val/d, (Nat.div_lt_iff_lt_mul hd).mpr
    (by simp [Nat.mul_comm])⟩)
  left_inv u := by
    apply Prod.ext <;> apply Fin.ext
    · simp [chainLabel, Nat.add_mod, Nat.mod_eq_of_lt u.1.isLt]
    · simp [chainLabel, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt u.1.isLt]
  right_inv x := Fin.ext (Nat.mod_add_div x.val d)

theorem scaled_length {n d k : ℕ} (hd : 0<d) (hk : 0<k) (r : Fin d) (s : Fin k) :
    lengthAt n (d*k) (chainLabel r s) = lengthAt (lengthAt n d r) k s := by
  apply Nat.le_antisymm <;> by_contra! h
  · have a := (length_iff (mul_pos hd hk) (chainLabel r s)).mp h
    change r.val + d*s.val + d*k*_ < n at a
    rw [show r.val+d*s.val+d*k*lengthAt (lengthAt n d r) k s =
      r.val+d*(s.val+k*lengthAt (lengthAt n d r) k s) by ring] at a
    exact (Nat.lt_irrefl _) ((length_iff hk s).mpr ((length_iff hd r).mpr a))
  · have a := (length_iff hd r).mp ((length_iff hk s).mp h)
    apply (Nat.lt_irrefl (lengthAt n (d*k) (chainLabel r s)))
    apply (length_iff (mul_pos hd hk) (chainLabel r s)).mpr
    change r.val + d*s.val+d*k*_ < n
    convert a using 1; ring

end Shellsort.F09.FourPass
end
