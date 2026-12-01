import Shellsort.F09DivisorTwo

noncomputable section
namespace Shellsort.F09
open Real Set MeasureTheory

def kappaTwo := sInf (reduced 2 '' Ioi 0)

private theorem L_on_positive : ContinuousOn L (Ioi 0) := by
  let D := fun p : ℝ × ℝ => max 0 (p.1*v p.2)
  let f := fun y t : ℝ => sqrt (D (y,t)+W (D (y,t)))
  have dc : Continuous D := by dsimp [D,v];fun_prop
  have fc : Continuous (Function.uncurry f) :=
    (dc.add (W_continuousOn.comp_continuous dc (fun p => show 0≤max 0 (p.1*v p.2) from le_max_left ..))).sqrt
  have c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) fc 0 1
  have eq (y : ℝ) (hy : 0<y) : L y=(∫ t : ℝ in 0..1, f y t)/sqrt π := by
    unfold L
    apply congrArg (fun z : ℝ => z/sqrt π)
    apply intervalIntegral.integral_congr
    intro t ht
    have htt : t∈Icc 0 1 := by simpa using ht
    have yv : 0≤y*v t := mul_nonneg hy.le (mul_nonneg htt.1 (sub_nonneg.mpr htt.2))
    dsimp [f,D];rw [max_eq_right yv]
  exact (c.div_const (sqrt π)).continuousOn.congr eq

private theorem reduced_two_cont : ContinuousOn (reduced 2) (Ioi 0) := by
  have invsq : ContinuousOn (fun z : ℝ => 1/z^2) (Ioi 0) := continuousOn_const.div (continuousOn_id.pow 2)
    (fun z h => pow_ne_zero 2 (ne_of_gt (show 0<z from h)))
  have lc := L_on_positive.comp invsq (fun z hz => show 0<1/z^2 by have zp : 0<z := hz; positivity)
  have bc : ContinuousOn B (Ioi 0) := continuousOn_id.mul lc
  exact (H_continuousOn.add (continuousOn_const.mul bc)).div_const _

private theorem reduced_two_outside {z : ℝ} (hz : 0<z) (out : z∉Icc (1/3:ℝ) 10) :
    (65:ℝ)/100≤reduced 2 z := by
  have ub : sqrt 2≤142/100 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have bb := (c_lower.le.trans (c_le_B hz))
  change 65/100≤(H z+((2:ℝ)-1)*B z)/sqrt 2
  rw [le_div_iff₀ (by positivity)]
  by_cases lo : z≤1/3
  · have ubz : (8/10:ℝ)^2≤c/z := (le_div_iff₀ hz).mpr (by linarith only [c_lower,lo])
    have hs := le_sqrt_of_sq_le ubz
    unfold H
    linarith only [hs,bb,ub,mul_nonneg hz.le (J_nonneg (1/z^2))]
  · have hi : 10≤z := by by_contra! bad;exact out ⟨le_of_not_ge lo,bad.le⟩
    have tm := shape_J_monotone (show (10:ℝ)∈Ioi 0 by norm_num) hz hi
    change 10*J (1/(10:ℝ)^2)≤z*J (1/z^2) at tm
    have j := verifiedQuadratureBounds.j10
    unfold H
    linarith only [tm,j,bb,ub,sqrt_nonneg (c/z)]

/-- The constrained positive-scale minimum is attained for divisor two,
with the same value in the one- and two-variable variational problems. -/
theorem divisor_two_attained :
    (∃ z∈Icc (1/3:ℝ) 10, reduced 2 z=kappaTwo ∧ ∀ t : ℝ,0<t → kappaTwo≤reduced 2 t) ∧
    (∃ a b : ℝ,0<a ∧ 0<b ∧ K 2 a b=kappaTwo ∧ ∀ x y : ℝ,0<x → 0<y → kappaTwo≤K 2 x y) := by
  let I := Icc (1/3:ℝ) 10
  have sub : I⊆Ioi 0 := fun z hz => show 0<z by linarith only [hz.1]
  obtain ⟨z,hz,min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (1/3:ℝ)≤10)) (reduced_two_cont.mono sub)
  have in1 : (1:ℝ)∈I := by norm_num [I]
  have all (q : ℝ) (qp : 0<q) : reduced 2 z≤reduced 2 q := by
    by_cases inside : q∈I
    · exact min inside
    · exact (min in1).trans (divisor_two_coarse_upper.le.trans ((by norm_num : (6431:ℝ)/10000≤65/100).trans (reduced_two_outside qp inside)))
  have ne : (reduced 2 '' Ioi 0).Nonempty := ⟨_,z,sub hz,rfl⟩
  have bdd : BddBelow (reduced 2 '' Ioi 0) := ⟨reduced 2 z,by rintro _ ⟨q,hq,rfl⟩;exact all q hq⟩
  have eq : reduced 2 z=kappaTwo := le_antisymm (le_csInf ne (by rintro _ ⟨q,hq,rfl⟩;exact all _ hq)) (csInf_le bdd ⟨z,sub hz,rfl⟩)
  have lower (q : ℝ) (qp : 0<q) : kappaTwo≤reduced 2 q := eq.ge.trans (all q qp)
  have zp : 0<z := sub hz
  obtain ⟨a,b,ap,bp,_,val⟩ := (K_slice (d:=2) (by decide) zp).1
  exact ⟨⟨z,hz,eq,lower⟩,⟨a,b,ap,bp,val.symm.trans eq,(K_lowerBounds (d:=2) (by decide) _).mpr lower⟩⟩

theorem divisor_two_lower_gap :
    (61546:ℝ)/100000≤kappaTwo ∧ (718514594:ℝ)/100000000000<kappaTwo-kappa := by
  obtain ⟨a,b,ap,bp,eq,_⟩ := divisor_two_attained.2
  have lo := verified_noncoprime_separation (d:=2) (by decide) ap bp
  rw [eq] at lo
  exact ⟨lo,by linarith only [lo,verified_kappa_precise.2]⟩

end Shellsort.F09
end
