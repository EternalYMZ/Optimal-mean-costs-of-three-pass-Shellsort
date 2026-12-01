import P01Proofs.LastFluctuation
import P01Proofs.FirstFluctuation

noncomputable section
namespace Shellsort.FiniteLower
open Real Finset
open scoped BigOperators

private theorem am_four (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    256*a*b*c^2 ≤ (a+b+2*c)^4 := by
  have left : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have right : 8*(a+b)*c ≤ (a+b+2*c)^2 := by nlinarith only [sq_nonneg (a+b-2*c)]
  nlinarith only [mul_le_mul_of_nonneg_right left (sq_nonneg c),
    mul_self_le_mul_self (by positivity : 0≤8*(a+b)*c) right]

private theorem combined {n h g R : ℝ} (np : 0<n) (hp : 0<h) (gp : 0<g)
    (tr : n*sqrt (n*h)/(26*g) ≤ R)
    (ls : n*min (g*sqrt h) (sqrt g*sqrt (sqrt (n*h)))/906 ≤ R) :
    (7/384:ℝ)*n*sqrt n ≤ n^2/(4*h)+R := by
  let a := n^2/(4*h)
  let b := n*sqrt (n*h)/(26*g)
  let c := n*(sqrt g*sqrt (sqrt (n*h)))/906
  let D := sqrt (n*h)
  let T := (7/384:ℝ)*n*sqrt n
  have dp : 0≤D := sqrt_nonneg _
  have sqD : D^2=n*h := sq_sqrt (by positivity)
  have a0 : 0≤a := by dsimp [a]; positivity
  have b0 : 0≤b := by dsimp [b]; positivity
  have c0 : 0≤c := by dsimp [c]; positivity
  have t0 : 0≤T := by dsimp [T]; positivity
  have br : b≤R := tr
  have sqT : T^2=(7/384:ℝ)^2*n^3 := by dsimp [T]; rw [mul_pow,sq_sqrt np.le]; ring
  change T ≤ a+R
  rcases le_total (g*sqrt h) (sqrt g*sqrt D) with hsmall|hlarge
  · have sv := pow_le_pow_left₀ (by positivity : 0≤g*sqrt h) hsmall 2
    rw [mul_pow,mul_pow,sq_sqrt hp.le,sq_sqrt gp.le,sq_sqrt dp] at sv
    have gh : g*h ≤ D := by
      apply le_of_mul_le_mul_left (a:=g) _ gp; nlinarith only [sv]
    have b' : n*h/26 ≤ b := by
      dsimp only [b]
      apply (le_div_iff₀ (by positivity : 0<26*g)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left gh np.le]
    have prod : 4*a*(n*h/26)=n^3/26 := by dsimp [a]; field_simp
    have target : T ≤ a+n*h/26 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sqT]
      nlinarith only [sq_nonneg (a-n*h/26),prod,pow_nonneg np.le 3]
    linarith
  · change n*min (g*sqrt h) (sqrt g*sqrt D)/906 ≤ R at ls
    rw [min_eq_right hlarge] at ls
    have cr : c≤R := ls
    have prod : 256*a*(b/3)*(c/3)^2 = 256*n^6/(4*26*27*906^2) := by
      dsimp only [a,b,c]
      simp only [div_pow,mul_pow,sq_sqrt gp.le,sq_sqrt (sqrt_nonneg _)]
      field_simp
      rw [sq_sqrt (mul_nonneg np.le hp.le)]; ring
    have coeff : T^4 ≤ 256*n^6/(4*26*27*906^2) := by
      rw [show T^4=(T^2)^2 by ring,sqT]
      norm_num1
      nlinarith only [pow_nonneg np.le 6]
    have bnd := am_four a (b/3) (c/3) a0 (by positivity) (by positivity)
    rw [prod] at bnd
    have val : T ≤ a+b/3+2*(c/3) :=
      le_of_pow_le_pow_left₀ (by norm_num : 4≠0) (by positivity) (coeff.trans bnd)
    linarith

private theorem trailing_transport {n h g : ℕ} (_hh : 0<h) (hg : 0<g) :
    uniformAverage (fun p : RankPlacement n => footrule (gapSort p h)) ≤
      2*g*(uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g hg:ℝ))+
      uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))) := by
  rw [←uniformAverage_add,←uniformAverage_const_mul]
  apply uniformAverage_mono
  intro p
  let q := gapSort p h
  let a : ℝ := gapInsertionCost q g hg
  let b : ℝ := gapInsertionCost (gapSort q g) 1 (by decide)
  have hz : footrule (Equiv.refl (Fin n)) = 0 := by simp [footrule,transport]
  have T := footrule_le_wordShiftDistance q [⟨g,hg⟩,⟨1,by decide⟩]
  simp only [List.map_cons,List.map_nil,sortWord,gapSort_one,hz,zero_add,wordShiftDistance,
    Nat.cast_one,one_mul,add_zero] at T
  change footrule q ≤ 2*((g:ℝ)*a+b) at T
  change footrule q ≤ 2*g*(a+b)
  have gr : (1:ℝ) ≤ g := by exact_mod_cast hg
  nlinarith only [T,mul_nonneg (sub_nonneg.mpr gr) (by dsimp [b]; positivity : 0≤b)]

/-- All large lengths, without any coprimality restriction. -/
theorem finite_lower_large {n h g : ℕ} (hn : 9216≤n) (hhn : h<n) (hgh : g<h) (hg : 2≤g) :
    let M := uniformAverage (fun p : RankPlacement n =>
      (threePassInsertionCost p h g (by omega) (by omega):ℝ))
    let C := uniformAverage (fun p : RankPlacement n =>
      (threePassComparisonCost p h g (by omega) (by omega):ℝ))
    (n:ℝ)*sqrt n/64 ≤ M ∧ (n:ℝ)*sqrt n/64 ≤ C := by
  have hh : 0<h := by omega
  have gp : 0<g := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  have gp' : 0<(g:ℝ) := by exact_mod_cast gp
  let M := uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p h g hh gp:ℝ))
  suffices shifts : (n:ℝ)*sqrt n/64 ≤ M from ⟨shifts,shifts.trans (uniform_threePassComparisonCost_bounds n h g hh gp).1⟩
  by_cases hc : h.Coprime g
  · let A := uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh:ℝ))
    let B := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g gp:ℝ))
    let C := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))
    have bp : 0≤B := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
    have a := uniform_firstPassCost_lower n h hh
    change (n:ℝ)^2/(4*h)-n/4≤A at a
    have whole : M=A+B+C := uniform_threePassInsertionCost_decomposition n h g hh gp
    have D := first_footrule_sharp (by omega : 16≤n) (by omega : 2≤h) hhn.le
    have tr := trailing_transport (n:=n) hh gp
    change _ ≤ 2*g*(B+C) at tr
    have lo := D.trans tr
    have rt : sqrt 2 ≤ (906:ℝ)/640 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    have small : (n:ℝ)*sqrt ((n:ℝ)*h)/(26*g) ≤ B+C := by
      have d' : (n:ℝ)*sqrt ((n:ℝ)*h)/13 ≤ _ :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<9*sqrt 2) (by linarith : 9*sqrt 2≤13)).trans lo
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    let s := min ((g:ℝ)*sqrt h) (sqrt g*sqrt (sqrt ((n:ℝ)*h)))
    let W := (g:ℝ)*sqrt ((h:ℝ)/g*min (g:ℝ) (sqrt (n/h:ℕ)))
    have round : s≤(5/4)*W := arc_scale_rounding n h g hh hhn.le gp
    have last := last_shifts_sharp hhn.le hgh.le hg hc
    have twop : 0<sqrt (2:ℝ) := by positivity
    change _ ≤ C at last
    have l : (n:ℝ)*W ≤ C*(512*sqrt 2) := by
      have h' := (div_le_iff₀ (by positivity)).mp last
      dsimp [W]; linarith
    have cp : 0≤C := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
    have ls : (n:ℝ)*s/906 ≤ B+C := by
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<906)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left round np.le, l, mul_le_mul_of_nonneg_left rt cp,bp]
    have bud := combined np hp gp' small ls
    have lower : (96:ℝ)≤sqrt n := (le_sqrt (by norm_num) np.le).mpr (by exact_mod_cast hn)
    nlinarith only [whole,a,bud,mul_le_mul_of_nonneg_right lower np.le]
  · let d := h.gcd g
    have dg : 0<d := Nat.gcd_pos_of_pos_left _ hh
    have ds : 2≤d := by change ¬d=1 at hc; omega
    have dd : d≤n := (Nat.le_of_dvd hh (Nat.gcd_dvd_left h g)).trans hhn.le
    have foot := (first_footrule_sharp (by omega : 16≤n) ds dd).trans
      ((uniform_common_gap_footrule_le_twoPass n h g d (Nat.gcd_dvd_left h g) (Nat.gcd_dvd_right h g)).trans
        (uniform_threePass_checkpoint_transport n h g hh gp).2)
    change _≤2*M at foot
    rw [sqrt_mul np.le] at foot
    have dr : sqrt 2 ≤ sqrt d := sqrt_le_sqrt (by exact_mod_cast ds)
    have scaled := mul_le_mul_of_nonneg_left dr (by positivity : 0≤(n:ℝ)*sqrt n)
    have low := (div_le_iff₀ (by positivity)).mp foot
    apply le_of_mul_le_mul_left (a:=sqrt 2) _ (by positivity)
    nlinarith only [low,scaled,mul_nonneg np.le (mul_nonneg (sqrt_nonneg (n:ℝ)) (sqrt_nonneg 2))]

end Shellsort.FiniteLower
end
