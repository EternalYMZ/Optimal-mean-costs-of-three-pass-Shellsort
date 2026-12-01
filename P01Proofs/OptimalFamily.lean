import P01Proofs.LiftRegret
import P01Proofs.GlobalLift

noncomputable section
namespace Shellsort.F09.FourPass
open Filter
open scoped Topology

private def fallback {m : ℕ} (hm : 4≤m) : LegalThreePassPair m :=
  ⟨(⟨3,by omega⟩, ⟨2,by omega⟩), by change 2≤2; decide, by change 2<3; decide⟩

private theorem eq_cost {n d k : ℕ} (hd : 0<d) (hk : 0<k) (b : Bool)
    (w : LegalThreePassPair (maxClass n d hd)) (v : LegalThreePassPair (maxClass n k hk))
    (eq : d=k) (H : w.val.1.val=v.val.1.val) (G : w.val.2.val=v.val.2.val) :
    liftedMean hd b w = liftedMean hk b v := by
  subst k
  have ev : w=v := Subtype.ext (Prod.ext (Fin.ext H) (Fin.ext G))
  rw [ev]

theorem optimal_quotient_iff {N : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    (b : Bool) (w : ∀ i, LegalThreePassPair (N i/2)) :
    Tendsto (fun i => quotientLift (by decide : 0<2) b (w i)/sizeScale (N i)) atTop (𝓝 (coefficient 2)) ↔
      (∀ᶠ i in atTop, divisor (w i)=1) ∧
        Tendsto (fun i => Metric.infDist (coordinates (w i)) optimalShapes) atTop (𝓝 0) := by
  have eq : coefficient 2=kappa/Real.sqrt ((2:ℕ):ℝ)+finalCoefficient 2 := by
    dsimp [coefficient, Law.coefficient, finalCoefficient]
    norm_num
    ring
  rw [eq, lift_limit_iff grow (by decide : 0<2) b w kappa]
  have q := verified_optimal_gap_families w (quotient_grows grow (by decide : 0<2))
  cases b
  · exact q.1
  · exact q.2

/-- Characterization for arbitrary initially legal lifted words: eventually d=2,
and the physical quotient gaps realize a coprime family approaching the full
F09 set of optimal shapes at the short residue size floor(n/2). -/
theorem verified_lift_families {N D : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    (lo : ∀ i, 4≤N i/2) (hd : ∀ i, 2≤D i) (b : Bool)
    (w : ∀ i, LegalThreePassPair (maxClass (N i) (D i) (by have := hd i; omega))) :
    Tendsto (fun i => liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i))
      atTop (𝓝 (coefficient 2)) ↔
      ∃ v : ∀ i, LegalThreePassPair (N i/2),
        (∀ᶠ i in atTop, D i=2 ∧ (w i).val.1.val=(v i).val.1.val ∧ (w i).val.2.val=(v i).val.2.val) ∧
        (∀ᶠ i in atTop, divisor (v i)=1) ∧
        Tendsto (fun i => Metric.infDist (coordinates (v i)) optimalShapes) atTop (𝓝 0) := by
  have transfer (v : ∀ i, LegalThreePassPair (N i/2)) (agrees : ∀ᶠ i in atTop,
      D i=2 ∧ (w i).val.1.val=(v i).val.1.val ∧ (w i).val.2.val=(v i).val.2.val) :
      ∀ᶠ i in atTop, liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i) =
        quotientLift (by decide : 0<2) b (v i)/sizeScale (N i) := by
    filter_upwards [agrees] with i m
    exact congrArg (fun x : ℝ => x/sizeScale (N i)) (eq_cost _ (by decide : 0<2) b (w i)
      (widen (class_range (N i) 2 ⟨0,by decide⟩).1 (v i)) m.1 m.2.1 m.2.2)
  constructor
  · intro lim
    have two := eventually_two_of_budget grow hd b w (fun _ h => lim.eventually_lt_const h)
    let U i : LegalThreePassPair (maxClass (N i) 2 (by decide)) :=
      if e : (w i).val.1.val<maxClass (N i) 2 (by decide) then
        ⟨(⟨(w i).val.1.val,e⟩,⟨(w i).val.2.val,(w i).property.2.trans e⟩),(w i).property⟩ else
        fallback ((lo i).trans (class_range (N i) 2 ⟨0,by decide⟩).1)
    have matchU i (e : D i=2) :
        (w i).val.1.val = (U i).val.1.val ∧ (w i).val.2.val = (U i).val.2.val := by
      have len : maxClass (N i) (D i) (by have := hd i; omega) = maxClass (N i) 2 (by decide) := by
        unfold maxClass lengthAt; simp [e]
      have ok := (w i).val.1.isLt.trans_eq len
      simp [U,ok]
    have eqU : ∀ᶠ i in atTop, liftedMean (by have := hd i; omega : 0<D i) b (w i) =
        liftedMean (by decide : 0<2) b (U i) := by
      filter_upwards [two] with i e
      exact eq_cost _ _ b (w i) (U i) e (matchU i e).1 (matchU i e).2
    let C := |coefficient 2|+1
    have cp : 0<C := by dsimp [C]; positivity
    have gap : coefficient 2<C := by dsimp [C]; linarith [le_abs_self (coefficient 2)]
    have cap : ∀ᶠ i in atTop, liftedMean (by decide : 0<2) b (U i)≤C*sizeScale (N i) := by
      filter_upwards [eqU,lim.eventually_lt_const gap,grow.eventually_ge_atTop 1] with i eq hi np
      rw [← eq]
      have pos : (0:ℝ)<N i := by exact_mod_cast np
      exact ((div_lt_iff₀ (mul_pos pos (Real.sqrt_pos.2 pos))).mp hi).le
    have short := eventually_legal_on_short grow (by decide : 0<2) b U cp cap
    let v i : LegalThreePassPair (N i/2) := if e : (w i).val.1.val<N i/2 then
      ⟨(⟨(w i).val.1.val,e⟩,⟨(w i).val.2.val,(w i).property.2.trans e⟩),(w i).property⟩ else fallback (lo i)
    have ev : ∀ᶠ i in atTop, D i=2 ∧ (w i).val.1.val=(v i).val.1.val ∧ (w i).val.2.val=(v i).val.2.val := by
      filter_upwards [two,short] with i e h
      have lt : (w i).val.1.val<N i/2 := (matchU i e).1.trans_lt h
      simp [e,v,lt]
    exact ⟨v,ev,(optimal_quotient_iff grow b v).mp (lim.congr' (transfer v ev))⟩
  · rintro ⟨v,ev,gd,al⟩
    exact ((optimal_quotient_iff grow b v).mpr ⟨gd,al⟩).congr' ((transfer v ev).mono fun _ h => h.symm)

end Shellsort.F09.FourPass
end
