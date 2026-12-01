import Shellsort.F09PhaseArc
import Shellsort.F09PhaseVisits
import Mathlib.Algebra.Order.Round

noncomputable section
namespace Shellsort.F09.Paper
open Finset

def phaseTent (p x : ℝ) : ℝ := min (min p (1-p)) |x-round x|
def phaseRounding (x : ℝ) : ℝ := Int.fract x*(1-Int.fract x)/2

private theorem phase_frac {g : ℕ} (hg : 0<g) (x y : ℕ) :
    Int.fract (((y:ℝ)-x)/g) = (((y+(g-x%g))%g:ℕ):ℝ)/g := by
  let a := x%g
  have ga : a≤g := (Nat.mod_lt x hg).le
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have rep : (a:ℝ)+(g:ℝ)*((x/g:ℕ):ℝ)=x := by exact_mod_cast Nat.mod_add_div x g
  have eq : ((y:ℝ)-x)/g = ((y+(g-a):ℕ):ℝ)/g + (-((x/g:ℕ):ℤ)-1 : ℤ) := by
    simp only [Nat.cast_add,Nat.cast_sub ga,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
    field_simp
    linarith only [rep]
  rw [eq,Int.fract_add_intCast,Int.fract_div_natCast_eq_div_natCast_mod]

private theorem loss {g ell : ℕ} (hg : 0<g) (hl : ell≤g) (x y : ℕ) :
    (cyclicArcLoss g ell x y:ℝ)/g=phaseTent (ell/g) (((y:ℝ)-x)/g) := by
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  have hd := (Nat.mod_lt (y+(g-x%g)) hg).le
  rw [phaseTent,abs_sub_round_eq_min,phase_frac hg]
  simp only [cyclicArcLoss,
    Nat.cast_min,Nat.cast_sub hl,Nat.cast_sub hd,←min_div_div_right gp.le,
    sub_div,div_self gp.ne']

private theorem rounding {g : ℕ} (hg : 0<g) (x y : ℕ) :
    visitRoundingNumerator g x y/(2*(g:ℝ)^2)=phaseRounding (((y:ℝ)-x)/g) := by
  let a := x%g
  let b := y%g
  have ha : a<g := Nat.mod_lt _ hg
  have hb : b<g := Nat.mod_lt _ hg
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  rw [phaseRounding,phase_frac hg,visitRoundingNumerator]
  have cut : (y+(g-a))%g=(b+(g-a))%g := by simp [b,Nat.mod_add_mod]
  change |(a:ℝ)-b| * (g-|(a:ℝ)-b|)/(2*g^2)=(((y+(g-a))%g:ℕ):ℝ)/g*(1-(((y+(g-a))%g:ℕ):ℝ)/g)/2
  rw [cut]
  rcases le_or_gt a b with ab|ba
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (show b+(g-a)-g<g by omega),
      show b+(g-a)-g=b-a by omega,Nat.cast_sub ab,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ab))]
    field_simp
    ring
  · rw [Nat.mod_eq_of_lt (show b+(g-a)<g by omega),Nat.cast_add,Nat.cast_sub ha.le,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ba.le))]
    field_simp
    ring

private theorem average_div {κ : Type*} [Fintype κ] (w f : κ → ℝ) (c : ℝ) :
    mean w (fun x => f x/c)=mean w f/c := by
  unfold mean
  rw [Finset.sum_div]
  simp only [mul_div_assoc]

/-- Both phase-averaged variances at an arbitrary integer binomial source size.
The signed difference is second copy minus first; the laws are identical. -/
theorem phase_variances {g ell : ℕ} (hg : 0<g) (hl : ell≤g) (s : ℕ) (t : ℝ) :
    let w := bernoulliVectorWeight t s
    let T := fun x y : Fin s → Bool => ((bitCount y:ℝ)-bitCount x)/g
    canonicalArcTrace g ell s t/g = mean w (fun x => mean w (fun y => phaseTent (ell/g) (T x y))) ∧
    (∑ a : Fin g, centeredSecond w (fun x => (residuePrefixCount g a.val (bitCount x):ℝ)))/g =
      s*t*(1-t)/(g:ℝ)^2+mean w (fun x => mean w (fun y => phaseRounding (T x y))) := by
  dsimp only
  have gp : (0:ℝ)<g := by exact_mod_cast hg
  constructor
  · rw [canonicalArcTrace_eq_phaseKernel g ell s t hg hl]
    simp only [←loss hg hl,average_div]
  · have V := binomial_phase_visit_variance g s t hg
    simp only [←rounding hg,average_div]
    field_simp
    linear_combination V

end Shellsort.F09.Paper
end
