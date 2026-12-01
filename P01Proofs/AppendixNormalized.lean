import P01Proofs.FirstFluctuation
import P01Proofs.LastFluctuation

noncomputable section
namespace Shellsort.FiniteLower
open Real

def transferAlpha : ℝ := 1/(18*sqrt 2)
def fourthTwo : ℝ := sqrt (sqrt 2)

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


private theorem round_arc {n h g : ℕ} (hn : h≤n) (hh : 0<h) (hg : 0<g) :
    let s := sqrt (n:ℝ)
    let t := sqrt (h:ℝ)
    let u := (g:ℝ)*t/s
    s*min u (sqrt u/fourthTwo) ≤ (g:ℝ)*sqrt ((h:ℝ)/g*min (g:ℝ) (sqrt (n/h:ℕ))) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hh.trans_le hn
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  have gp : 0<(g:ℝ) := by exact_mod_cast hg
  let s := sqrt (n:ℝ)
  let t := sqrt (h:ℝ)
  let w := sqrt (n/h:ℕ)
  let u := (g:ℝ)*t/s
  have sp : 0<s := sqrt_pos.mpr np
  have tp : 0<t := sqrt_pos.mpr hp
  have wp : 0≤w := sqrt_nonneg _
  have up : 0<u := by dsimp only [u]; positivity
  have y : fourthTwo^2=sqrt 2 := sq_sqrt (sqrt_nonneg _)
  have yp : 0<fourthTwo := by unfold fourthTwo; positivity
  have us : u*s=(g:ℝ)*t := div_mul_cancel₀ _ sp.ne'
  have ts : t^2=h := sq_sqrt hp.le
  change s*min u (sqrt u/fourthTwo) ≤ (g:ℝ)*sqrt ((h:ℝ)/g*min (g:ℝ) w)
  rcases le_total (g:ℝ) w with ll|ll
  · rw [min_eq_left ll,div_mul_cancel₀ _ gp.ne']
    exact (mul_le_mul_of_nonneg_left (min_le_left ..) sp.le).trans (le_of_eq (by rw [mul_comm,us]))
  · rw [min_eq_right ll]
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right ..) sp.le)
    have nx : n≤2*h*(n/h) := by
      have m1 : 1≤n/h := (Nat.le_div_iff_mul_le hh).mpr (by simpa using hn)
      have bound := Nat.lt_mul_div_succ n hh
      have h2 : h*(n/h+1)≤h*((n/h)+(n/h)) := Nat.mul_le_mul_left h (by omega)
      nlinarith only [bound,h2]
    have bound : s≤sqrt 2*t*w := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,ts,show w^2=((n/h:ℕ):ℝ) from sq_sqrt (Nat.cast_nonneg _),
        sq_sqrt (by norm_num : (0:ℝ)≤2),show s^2=n from sq_sqrt np.le]
      exact_mod_cast nx
    have prod : s^2*u≤(g:ℝ)*(h:ℝ)*w*sqrt 2 := by
      calc
        _ = s*((g:ℝ)*t) := by rw [←us]; ring
        _ ≤ (sqrt 2*t*w)*((g:ℝ)*t) := mul_le_mul_of_nonneg_right bound (by positivity)
        _ = _ := by rw [←ts]; ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,div_pow,sq_sqrt up.le,y,mul_pow,sq_sqrt (show 0≤(h:ℝ)/g*w by positivity)]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    convert prod using 1; field_simp

/-- The three normalized estimates used jointly by the two appendix statements. -/
theorem normalized_lower {n h g : ℕ} (hhn : h<n) (hgh : g<h) (hg : 2≤g) (hc : h.Coprime g) :
    let s := sqrt (n:ℝ)
    let a := (h:ℝ)/s
    let u := (g:ℝ)*sqrt h/s
    let A := uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h (by omega):ℝ))
    let B := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g (by omega):ℝ))
    let C := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))
    1/(4*a)-1/(4*s) ≤ A/(n*s) ∧
      transferAlpha*a/u ≤ (B+C)/(n*s) ∧
      min u (sqrt u/fourthTwo)/(512*sqrt 2) ≤ (B+C)/(n*s) := by
  have hh : 0<h := by omega
  have gp : 0<g := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  have gr : 0<(g:ℝ) := by exact_mod_cast gp
  let s := sqrt (n:ℝ)
  let t := sqrt (h:ℝ)
  let a := (h:ℝ)/s
  let u := (g:ℝ)*t/s
  let A := uniformAverage (fun p : RankPlacement n => (gapInsertionCost p h hh:ℝ))
  let B := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort p h) g gp:ℝ))
  let C := uniformAverage (fun p : RankPlacement n => (gapInsertionCost (gapSort (gapSort p h) g) 1 (by decide):ℝ))
  have sp : 0<s := sqrt_pos.mpr np
  have tp : 0<t := sqrt_pos.mpr hp
  have two : 0<sqrt (2:ℝ) := by positivity
  have s2 : s^2=n := sq_sqrt np.le
  have t2 : t^2=h := sq_sqrt hp.le
  change 1/(4*a)-1/(4*s) ≤ A/(n*s) ∧ transferAlpha*a/u ≤ (B+C)/(n*s) ∧ _
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_,(le_div_iff₀ (by positivity)).mpr ?_,(le_div_iff₀ (by positivity : 0<(n:ℝ)*s)).mpr ?_⟩
  · convert uniform_firstPassCost_lower n h hh using 1
    unfold a; field_simp; rw [s2]
  · have foot := (first_footrule_all (by omega : 2≤h) hhn.le).trans (trailing_transport (n:=n) hh gp)
    rw [sqrt_mul np.le] at foot
    change (n:ℝ)*(s*t)/(9*sqrt 2) ≤ 2*g*(B+C) at foot
    have bnd : (n:ℝ)*s*t/(18*sqrt 2*g) ≤ B+C := by
      apply (div_le_iff₀ (by positivity)).mpr
      have v := (div_le_iff₀ (by positivity)).mp foot
      linarith only [v]
    convert bnd using 1
    dsimp only [transferAlpha,a,u]; field_simp; rw [←t2]
  · change min u (sqrt u/fourthTwo)/(512*sqrt 2)*(n*s)≤B+C
    have endp := last_shifts_sharp hhn.le hgh.le hg hc
    change _≤C at endp
    have round := round_arc hhn.le hh gp
    change s*min u (sqrt u/fourthTwo) ≤ _ at round
    have b0 : 0≤B := uniformAverage_nonneg _ (fun _ => Nat.cast_nonneg _)
    apply le_trans _ (show C≤B+C by linarith only [b0])
    apply le_trans _ endp
    apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<512*sqrt 2)).mpr
      (show min u (sqrt u/fourthTwo)*(n*s) ≤ (n:ℝ)*g*_ by nlinarith only [mul_le_mul_of_nonneg_left round np.le]) |>.trans_eq' (by ring)
end Shellsort.FiniteLower
end
