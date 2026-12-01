import Shellsort.F09PhaseVisitMoments
import Shellsort.CyclicArcTrace

noncomputable section
namespace Shellsort.FiniteLower
open Finset
open scoped BigOperators

private def clip (r : ℕ) (z : ℝ) := if |z|≤r then |z| else 0

private theorem dist_cast (a b : ℕ) : |(a:ℝ)-b|=(Nat.dist a b:ℕ) := by
  rcases le_total a b with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem clip_trace {g ell k m : ℕ} {t : ℝ} (hg : 0<g) (hl : ell≤g) (hk : k≤m) (ht : t ∈ Set.Icc 0 1) :
    binomialDifferenceMean k t (clip (min ell (g-ell))) ≤ canonicalArcTrace g ell m t := by
  simpa only [binomialDifferenceMean,clip,dist_cast,Nat.cast_le] using truncated_binomial_le_trace g ell k m t hg hl hk ht

private theorem one_clip {r : ℕ} {t : ℝ} (hr : 1≤r) : binomialDifferenceMean 1 t (clip r)=2*t*(1-t) := by
  rw [binomialDifferenceMean_succ 0 t]
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  simp [binomialDifferenceMean,bitCount,mean_const _ (bernoulliVectorWeight_sum t 0),clip,h]
  ring

private theorem clip_bound {k r : ℕ} {t : ℝ} (hk : 0<k) (hr : 2*Real.sqrt k ≤ r)
    (lo : 1/4≤t) (hi : t≤3/4) : Real.sqrt k/4 ≤ binomialDifferenceMean k t (clip r) := by
  let v := 2*k*(t*(1-t))
  let w := bernoulliVectorWeight t k
  let q := Real.sqrt (3*v)
  let b := Real.sqrt k
  let W := binomialDifferenceMean k t
  have h0 := bernoulliVectorWeight_nonneg t (show t∈Set.Icc 0 1 from ⟨by linarith,by linarith⟩) k
  have mono {F G : ℝ → ℝ} (H : ∀ z, F z ≤ G z) : W F ≤ W G :=
    phaseMean_mono w h0 fun _ => phaseMean_mono w h0 fun _ => H _
  have add (F G : ℝ → ℝ) : W (fun z => F z+G z)=W F+W G := by simp only [W,binomialDifferenceMean,mean_add]
  have scale (a : ℝ) (F : ℝ → ℝ) : W (fun z => a*F z)=a*W F := by simp only [W,binomialDifferenceMean,phaseMean_scale]
  have vLo : 3*(k:ℝ)/8 ≤ v := by
    dsimp [v]; nlinarith only [mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi))]
  have vHi : v ≤ (k:ℝ)/2 := by dsimp [v]; nlinarith only [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg (t-1/2))]
  have kr : 0<(k:ℝ) := by exact_mod_cast hk
  have vp : 0<v := by linarith
  have qp : 0<q := Real.sqrt_pos.mpr (by positivity)
  have q2 : q^2=3*v := Real.sq_sqrt (by positivity)
  have bp : 0<b := Real.sqrt_pos.mpr kr
  have b2 : b^2=(k:ℝ) := Real.sq_sqrt kr.le
  have m2 : W (fun z => z^2)=v := by
    dsimp [W,binomialDifferenceMean,v]
    rw [phase_two_copy_square _ _ (bernoulliVectorWeight_sum t k),phase_bitCount_exact_variance]; ring
  have m4 : W (fun z => z^4) ≤ 3*v^2 := by
    rw [show W (fun z => z^4) = _ from binomialDifference_fourth k t]
    have hp : 0 ≤ (k:ℝ)*(t*(1-t)) := mul_nonneg kr.le (mul_nonneg (by linarith) (by linarith))
    have hv : 0≤12*(t*(1-t))-2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    dsimp [v]; nlinarith only [mul_nonneg hp hv]
  have point (z : ℝ) : 3*q^2*z^2 ≤ 2*q^3*|z|+z^4 := by
    have h := mul_nonneg (mul_nonneg (abs_nonneg z) (show 0 ≤ |z|+2*q by positivity)) (sq_nonneg (|z|-q))
    have s := sq_abs z
    nlinarith only [h,congrArg (fun x : ℝ => x^2) s,congrArg (fun x : ℝ => q^2*x) s]
  have pol := mono point
  simp only [add,scale,m2] at pol
  have absLo : v ≤ q*W abs := by
    apply le_of_mul_le_mul_left (a:=2*q^2) _ (by positivity)
    nlinarith only [pol,m4,congrArg (fun x : ℝ => v*x) q2]
  have ratio : q*(11/32*b) ≤ v := by
    apply le_of_sq_le_sq _ vp.le
    rw [mul_pow,mul_pow,q2,b2]
    nlinarith only [mul_nonneg vp.le (sub_nonneg.mpr vLo),mul_nonneg vp.le kr.le]
  have absB : 11/32*b ≤ W abs := le_of_mul_le_mul_left (ratio.trans absLo) qp
  have pointTail (z : ℝ) : (r:ℝ)^3*|z| ≤ (r:ℝ)^3*clip r z+z^4 := by
    unfold clip
    split_ifs with h
    · linarith [pow_nonneg (sq_nonneg z) 2]
    · simp only [mul_zero,zero_add]
      have rd := pow_le_pow_left₀ (Nat.cast_nonneg r) (le_of_not_ge h) 3
      have h' := mul_le_mul_of_nonneg_right rd (abs_nonneg z)
      simpa only [←pow_succ,Even.pow_abs (by decide : Even 4)] using h'
  have tail := mono pointTail
  simp only [add,scale] at tail
  have upper : W (fun z => z^4) ≤ (3/4)*(k:ℝ)^2 := by
    apply m4.trans
    nlinarith only [mul_self_le_mul_self vp.le vHi]
  have r3 := pow_le_pow_left₀ (by positivity : 0≤2*b) hr 3
  have rp : 0<(r:ℝ) := by change 2*b≤_ at hr; linarith
  apply le_of_mul_le_mul_left (a:=(r:ℝ)^3) _ (by positivity)
  have key : (3/4)*(k:ℝ)^2 ≤ (r:ℝ)^3*(3/32*b) := by
    rw [←b2]
    nlinarith only [mul_le_mul_of_nonneg_right r3 bp.le]
  change (r:ℝ)^3*(b/4) ≤ _
  nlinarith only [tail,upper,key,mul_le_mul_of_nonneg_left absB (pow_nonneg rp.le 3)]

/-- Central-threshold variance trace with a uniform positive floor and a
width-dependent estimate strong enough for the final-pass coefficient. -/
theorem trace_sharp {g ell m : ℕ} {t : ℝ} (hg : 0<g) (hell : 0<ell) (hl : ell<g)
    (hm : 0<m) (lo : 1/4≤t) (hi : t≤3/4) :
    let r := min ell (g-ell)
    3/8 ≤ canonicalArcTrace g ell m t ∧ min (r:ℝ) (Real.sqrt m)/9 ≤ canonicalArcTrace g ell m t := by
  let r := min ell (g-ell)
  have hr : 0<r := lt_min hell (by omega)
  have ht : t ∈ Set.Icc 0 1 := ⟨by linarith,by linarith⟩
  have one := clip_trace hg hl.le (k:=1) hm ht
  rw [one_clip hr] at one
  have lo' : 3/8 ≤ canonicalArcTrace g ell m t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  refine ⟨lo',?_⟩
  change min (r:ℝ) (Real.sqrt m)/9 ≤ _
  by_cases small : r<4
  · have hr' : (r:ℝ)≤3 := by exact_mod_cast (show r≤3 by omega)
    linarith [min_le_left (r:ℝ) (Real.sqrt m)]
  let k := min m (r^2/4)
  have big : 16≤r^2 := by nlinarith [show 4≤r by omega, sq_nonneg (r:ℤ)]
  have kpos : 0<k := lt_min hm (by omega)
  have ks : k*4≤r^2 := (Nat.mul_le_mul_right 4 (min_le_right m (r^2/4))).trans (Nat.div_mul_le_self _ _)
  have root : 2*Real.sqrt k ≤ r := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg r)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
    nlinarith only [show (k:ℝ)*4≤(r:ℝ)^2 by exact_mod_cast ks]
  apply le_trans _ ((clip_bound kpos root lo hi).trans (clip_trace hg hl.le (min_le_left _ _) ht))
  rcases le_total m (r^2/4) with H | H
  · rw [show k=m from min_eq_left H]
    linarith [min_le_right (r:ℝ) (Real.sqrt m),Real.sqrt_nonneg (m:ℝ)]
  · have e : k=r^2/4 := min_eq_right H
    have rr : 16*r^2≤81*k := by omega
    have bd : (r:ℝ) ≤ 9/4*Real.sqrt k := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
      nlinarith only [show 16*(r:ℝ)^2≤81*k by exact_mod_cast rr]
    linarith [min_le_left (r:ℝ) (Real.sqrt m)]

/-- The exact central-window width coefficient in Appendix D. -/
theorem trace_paper {g ell m : ℕ} {t : ℝ} (hg : 0<g) (hell : 0<ell) (hl : ell<g)
    (hm : 0<m) (lo : 1/4≤t) (hi : t≤3/4) :
    let r := min ell (g-ell)
    3/8 ≤ canonicalArcTrace g ell m t ∧
      min (r:ℝ) (Real.sqrt m)/(6*Real.sqrt 2) ≤ canonicalArcTrace g ell m t := by
  let r := min ell (g-ell)
  have ht : t ∈ Set.Icc 0 1 := ⟨by linarith,by linarith⟩
  have flo := (trace_sharp hg hell hl hm lo hi).1
  have rt : (4:ℝ)/3≤Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨flo,?_⟩
  change min (r:ℝ) (Real.sqrt m)/(6*Real.sqrt 2) ≤ _
  by_cases small : r<4
  · apply LE.le.trans _ flo
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [show (r:ℝ)≤3 by exact_mod_cast (show r≤3 by omega),min_le_left (r:ℝ) (Real.sqrt m),rt]
  let k := min m (r^2/4)
  have big : 16≤r^2 := by nlinarith [show 4≤r by omega,sq_nonneg (r:ℤ)]
  have kp : 0<k := lt_min hm (by omega)
  have ks : k*4≤r^2 := (Nat.mul_le_mul_right 4 (min_le_right m (r^2/4))).trans (Nat.div_mul_le_self _ _)
  have root : 2*Real.sqrt k≤r := by
    apply le_of_sq_le_sq _ (Nat.cast_nonneg r)
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
    nlinarith only [show (k:ℝ)*4≤(r:ℝ)^2 by exact_mod_cast ks]
  apply le_trans _ ((clip_bound kp root lo hi).trans (clip_trace hg hl.le (min_le_left _ _) ht))
  apply (div_le_iff₀ (by positivity)).mpr
  rcases le_total m (r^2/4) with H|H
  · rw [show k=m from min_eq_left H]
    nlinarith only [min_le_right (r:ℝ) (Real.sqrt m),Real.sqrt_nonneg (m:ℝ),
      mul_le_mul_of_nonneg_left rt (Real.sqrt_nonneg (m:ℝ))]
  · have eq : k=r^2/4 := min_eq_right H
    have rr : 2*r^2≤9*k := by
      by_cases f : r=4
      · rw [eq,f]; decide
      have bound : 25≤r^2 := by nlinarith [show 5≤r by omega,sq_nonneg (r:ℤ)]
      omega
    have bd : (r:ℝ)≤(Real.sqrt k/4)*(6*Real.sqrt 2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg k),mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
      nlinarith only [show 2*(r:ℝ)^2≤9*(k:ℝ) by exact_mod_cast rr]
    exact (min_le_left ..).trans bd

end Shellsort.FiniteLower
end
