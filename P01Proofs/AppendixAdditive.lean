import P01Proofs.AppendixNormalized
noncomputable section
namespace Shellsort.FiniteLower
open Real

def additiveConstant : ℝ := 1/((2:ℝ)^(15/4:ℝ)*(3:ℝ)^(5/4:ℝ))

private theorem additive_fourth : additiveConstant^4 = 1/((2:ℝ)^15*3^5) := by
  rw [additiveConstant,div_pow,one_pow,mul_pow]
  have p (x : ℝ) (hx : 0≤x) (q : ℕ) : (x^((q:ℝ)/4))^4=x^q := by
    rw [←Real.rpow_natCast (n:=4),←Real.rpow_mul hx]; norm_num
  exact congrArg₂ (fun a b : ℝ => 1/(a*b)) (p 2 (by norm_num) 15) (p 3 (by norm_num) 5)

private theorem additive_small : additiveConstant≤1/18 := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 4≠0) (by norm_num)
  rw [additive_fourth]; norm_num

private theorem am_four (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    256*a*b*c^2 ≤ (a+b+2*c)^4 := by
  have left : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have right : 8*(a+b)*c ≤ (a+b+2*c)^2 := by nlinarith only [sq_nonneg (a+b-2*c)]
  nlinarith only [mul_le_mul_of_nonneg_right left (sq_nonneg c),
    mul_self_le_mul_self (by positivity : 0≤8*(a+b)*c) right]


private theorem normalized_additive {a u X Y s : ℝ} (ap : 0<a) (up : 0<u)
    (hA : 1/(4*a)-1/(4*s)≤X)
    (hB : transferAlpha*a/u≤Y) (hC : min u (sqrt u/fourthTwo)/(512*sqrt 2)≤Y) :
    additiveConstant-1/(4*s) ≤ X+Y := by
  let A := 1/(4*a)
  let B := transferAlpha*a/u
  let C := sqrt u/fourthTwo/(512*sqrt 2)
  have alpha : 0<transferAlpha := by unfold transferAlpha; positivity
  have tp : 0<fourthTwo := by unfold fourthTwo; positivity
  have sq : fourthTwo^2=sqrt 2 := sq_sqrt (sqrt_nonneg _)
  have sq2 : (sqrt (2:ℝ))^2=2 := sq_sqrt (by norm_num)
  have a0 : 0≤A := by dsimp [A]; positivity
  have b0 : 0≤B := by dsimp [B]; positivity
  have c0 : 0≤C := by dsimp [C]; positivity
  have qb : B≤Y := hB
  change A-1/(4*s)≤X at hA
  rcases le_total u (sqrt u/fourthTwo) with hl|hl
  · have one : 1≤fourthTwo := by unfold fourthTwo; exact (one_le_sqrt).mpr ((one_le_sqrt).mpr (by norm_num))
    have u1 : u≤1 := by
      have v := (le_div_iff₀ tp).mp hl
      have w : u≤sqrt u := (by simpa using mul_le_mul_of_nonneg_left one up.le : u≤u*fourthTwo) |>.trans v
      by_contra! bad
      nlinarith only [mul_self_le_mul_self up.le w,sq_sqrt up.le,mul_pos up (show 0<u-1 by linarith)]
    have al : (1/18:ℝ)^2 ≤ transferAlpha := by
      unfold transferAlpha
      apply (le_div_iff₀ (by positivity)).mpr
      have z : sqrt (2:ℝ)≤2 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
      linarith
    have b' : transferAlpha*a≤B := (le_div_iff₀ up).mpr (by nlinarith only [mul_le_mul_of_nonneg_left u1 (mul_nonneg alpha.le ap.le)])
    have prod : 4*A*(transferAlpha*a) = transferAlpha := by dsimp [A]; field_simp
    have v : (1/18:ℝ) ≤ A+transferAlpha*a := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [sq_nonneg (A-transferAlpha*a),prod,al]
    linarith only [additive_small,v,b',qb,hA]
  · rw [min_eq_right hl] at hC
    have cy : C≤Y := hC
    have times : 256*A*(B/3)*(C/3)^2 = 1/((2:ℝ)^15*3^5) := by
      dsimp only [A,B,C,transferAlpha]
      simp only [div_pow,mul_pow,sq_sqrt up.le,sq,sq2]
      field_simp
      nlinarith only [sq2]
    have v := am_four A (B/3) (C/3) a0 (by positivity) (by positivity)
    rw [times,←additive_fourth] at v
    have z := le_of_pow_le_pow_left₀ (by norm_num : 4≠0) (by positivity : 0≤A+B/3+2*(C/3)) v
    linarith only [z,hA,qb,cy]

/-- Appendix 06, Proposition p1-prop:additive-lower, for every legal gap pair. -/
theorem additive_lower {n h g : ℕ} (hhn : h<n) (hgh : g<h) (hg : 2≤g) :
    let M := uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p h g (by omega) (by omega):ℝ))
    (n:ℝ)*sqrt n/((2:ℝ)^(15/4:ℝ)*(3:ℝ)^(5/4:ℝ)) - n/4 ≤ M := by
  have hh : 0<h := by omega
  have gp : 0<g := by omega
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(h:ℝ) := by exact_mod_cast hh
  let s := sqrt (n:ℝ)
  have sp : 0<s := sqrt_pos.mpr np
  let M := uniformAverage (fun p : RankPlacement n => (threePassInsertionCost p h g hh gp:ℝ))
  suffices norm : additiveConstant*((n:ℝ)*s)-n/4≤M by
    dsimp only [additiveConstant,s] at norm; convert norm using 1; ring
  by_cases hc : h.Coprime g
  · obtain ⟨c1,c2,c3⟩ := normalized_lower hhn hgh hg hc
    have z := normalized_additive (show 0<(h:ℝ)/s by positivity) (show 0<(g:ℝ)*sqrt h/s by positivity) c1 c2 c3
    rw [←add_div] at z
    have decomp := uniform_threePassInsertionCost_decomposition n h g hh gp
    change M=_ at decomp
    rw [add_assoc] at decomp
    rw [←decomp] at z
    have fin := (le_div_iff₀ (by positivity : 0<(n:ℝ)*s)).mp z
    convert fin using 1; field_simp; ring
  · let d := h.gcd g
    have ds : 2≤d := by have dp : 0<d := Nat.gcd_pos_of_pos_left _ hh; change ¬d=1 at hc; omega
    have dn : d≤n := (Nat.le_of_dvd hh (Nat.gcd_dvd_left h g)).trans hhn.le
    have foot := (first_footrule_all ds dn).trans ((uniform_common_gap_footrule_le_twoPass n h g d
      (Nat.gcd_dvd_left h g) (Nat.gcd_dvd_right h g)).trans (uniform_threePass_checkpoint_transport n h g hh gp).2)
    rw [sqrt_mul np.le] at foot
    change (n:ℝ)*(s*sqrt d)/(9*sqrt 2)≤2*M at foot
    have dr : sqrt 2 ≤ sqrt d := sqrt_le_sqrt (by exact_mod_cast ds)
    have lo : (n:ℝ)*s/18≤M := by
      apply le_of_mul_le_mul_left (a:=9*sqrt 2) _ (by positivity)
      have z := (div_le_iff₀ (by positivity)).mp foot
      nlinarith only [z,mul_le_mul_of_nonneg_left dr (mul_nonneg np.le sp.le)]
    nlinarith only [lo,mul_le_mul_of_nonneg_right additive_small (mul_nonneg np.le sp.le),np]
end Shellsort.FiniteLower
end
