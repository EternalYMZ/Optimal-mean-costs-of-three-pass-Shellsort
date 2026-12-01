import P01Proofs.SemiGrid
import P01Proofs.AbsoluteMoment
import ReviewJK.ArcAssembly
import Shellsort.F09PhaseArcCostLimit

noncomputable section
namespace Shellsort.F09.Rate
open Real Finset
open scoped BigOperators

private theorem binomial_abs {m : ℕ} {p : ℝ} (pp : p∈Set.Icc 0 1) :
    |mean (bernoulliVectorWeight p m) (fun z => |(bitCount z:ℝ)-m*p|)-
      sqrt (2/π)*sqrt ((m:ℝ)*v p)|≤2 := by
  let w := fun _ : Fin m => bernoulliWeight p
  let X := fun (_ : Fin m) (b : Bool) => (if b then (1:ℝ) else 0)-p
  have w0 s a : 0≤w s a := bernoulliWeight_nonneg p pp a
  have w1 s : ∑ a,w s a=1 := bernoulliWeight_sum p
  have cent s : mean (w s) (X s)=0 := by simp [w,X,mean,bernoulliWeight];ring
  have second s : mean (w s) (fun a => X s a^2)=v p := by simp [w,X,mean,bernoulliWeight,v];ring
  have variance : (∑ s,mean (w s) (fun a => X s a^2))=(m:ℝ)*v p := by simp [second,nsmul_eq_mul]
  have cap s a : |X s a|≤1 := by cases a <;> simp [X,abs_le] <;> constructor <;> linarith only [pp.1,pp.2]
  have norm := Stein.normal_abs_bounded w X w0 w1 cent variance zero_le_one cap
  have eq (z : Fin m → Bool) : ∑ s,X s (z s)=(bitCount z:ℝ)-m*p := by
    simp [X,bitCount,sum_sub_distrib,nsmul_eq_mul]
  simp only [eq,Stein.errorConstant_eq_one,mul_one] at norm
  exact norm

private theorem arc_rate {h g ell : ℕ} (hp : 0<h) (gp : 0<g) (el : ell≤g) :
    |JK.referenceArc h g ell-sqrt (2/π)*sqrt h*sqrt (v ((ell:ℝ)/g))|≤4 := by
  let p := (ell:ℝ)/g
  let m := h-1
  let k := ((h*ell/g:ℕ):ℝ)
  let w := bernoulliVectorWeight p m
  let f := fun z : Fin m → Bool => (bitCount z:ℝ)-(m:ℝ)*p
  let c := sqrt (2/π)
  have p01 : p∈Set.Icc 0 1 := ⟨by dsimp [p]; positivity,(div_le_one (by exact_mod_cast gp : (0:ℝ)<g)).mpr (by exact_mod_cast el)⟩
  have m1 : (m:ℝ)+1=h := by exact_mod_cast Nat.sub_add_cancel hp
  have v0 : 0≤v p := mul_nonneg p01.1 (sub_nonneg.mpr p01.2)
  have svle : sqrt (v p)≤1 := sqrt_le_one.mpr (by unfold v;nlinarith only [sq_nonneg (p-1/2)])
  have c1 : c≤1 := sqrt_le_one.mpr ((div_le_one pi_pos).mpr (by linarith only [pi_gt_three]))
  have gpos : (0:ℝ)<g := by exact_mod_cast gp
  have k0 : k≤(h:ℝ)*p := by
    rw [show (h:ℝ)*p=((h*ell:ℕ):ℝ)/g by dsimp [p];push_cast;ring]
    apply (le_div_iff₀ gpos).mpr
    dsimp only [k]
    exact_mod_cast Nat.div_mul_le_self (h*ell) g
  have k1 : (h:ℝ)*p<k+1 := by
    rw [show (h:ℝ)*p=((h*ell:ℕ):ℝ)/g by dsimp [p];push_cast;ring]
    apply (div_lt_iff₀ gpos).mpr
    dsimp only [k]
    have z := Nat.lt_mul_div_succ (h*ell) gp
    rw [Nat.mul_comm g] at z
    exact_mod_cast z
  have drift : |(m:ℝ)*p-k|≤1 := by
    have h : (h:ℝ)*p=(m:ℝ)*p+p := by rw [←m1];ring
    rw [abs_le];constructor <;> linarith only [k0,k1,h,p01.1,p01.2]
  have shift := (phase_mean_abs_shift w f (bernoulliVectorWeight_nonneg p p01 _) (bernoulliVectorWeight_sum p m) ((m:ℝ)*p-k)).trans drift
  have id (z) : f z+((m:ℝ)*p-k)=(bitCount z:ℝ)-k := by dsimp [f];ring
  simp_rw [id] at shift
  have n := binomial_abs (m:=m) p01
  rw [sqrt_mul (Nat.cast_nonneg m)] at n
  have sm : sqrt (m:ℝ)≤sqrt h := sqrt_le_sqrt (by linarith only [m1])
  have sh : sqrt (h:ℝ)≤sqrt m+1 := sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith only [sq_sqrt (Nat.cast_nonneg m (α:=ℝ)),m1,sqrt_nonneg (m:ℝ)]⟩
  have delta : |c*(sqrt m*sqrt (v p))-c*sqrt h*sqrt (v p)|≤1 := by
    rw [show c*(sqrt m*sqrt (v p))-c*sqrt h*sqrt (v p)=-(c*sqrt (v p)*(sqrt h-sqrt m)) by ring,
      abs_neg,abs_of_nonneg (mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (sub_nonneg.mpr sm))]
    have z : c*sqrt (v p)≤1 := (mul_le_of_le_one_right (sqrt_nonneg _) svle).trans c1
    exact (mul_le_of_le_one_right (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (show sqrt h-sqrt m≤1 by linarith only [sh])).trans z
  change |mean w (fun z => |(bitCount z:ℝ)-k|)-c*sqrt h*sqrt (v p)|≤4
  exact ((abs_sub_le _ (mean w (fun z => |f z|)) _).trans
    (add_le_add shift ((abs_sub_le _ (c*(sqrt m*sqrt (v p))) _).trans (add_le_add n delta)))).trans_eq (by norm_num)

def Jinf := sqrt (π/128)

theorem Jinf_identity : Jinf = sqrt (2/π)*(π/8)/2 := by
  unfold Jinf;rw [sqrt_div pi_pos.le,sqrt_div (by norm_num : 0≤(2:ℝ))]
  have p := sq_sqrt pi_pos.le
  have two := sq_sqrt (by norm_num : 0≤(2:ℝ))
  have pos := sqrt_pos.mpr pi_pos
  have sqrt128 : sqrt 128=8*sqrt 2 := by rw [show (128:ℝ)=8^2*2 by norm_num,sqrt_mul (by norm_num),sqrt_sq (by norm_num)]
  rw [sqrt128];field_simp; nlinarith only [p,two]

theorem psi_rate {h g : ℕ} (hp : 0<h) (gp : 0<g) :
    |JK.psi h g/((g:ℝ)*sqrt h)-Jinf|≤2/sqrt h+sqrt (2/π)/(2*g) := by
  let c := sqrt (2/π)
  let F := fun x => sqrt (v x)
  have h0 : 0<sqrt (h:ℝ) := sqrt_pos.mpr (by exact_mod_cast hp)
  have g0 : (0:ℝ)<g := by exact_mod_cast gp
  have mean0 : JK.referenceArc h g 0=0 := by
    simpa [JK.referenceArc] using phase_bitCount_mean (h-1) 0
  have sumEq : (∑ ell ∈ (range g).erase 0,JK.referenceArc h g ell)=∑ ell ∈ range g,JK.referenceArc h g ell := by
    simpa [mean0] using sum_erase_add (range g) (JK.referenceArc h g) (mem_range.mpr gp)
  have sm := (abs_sum_le_sum_abs (fun ell => JK.referenceArc h g ell - (c*sqrt h)*F ((ell:ℝ)/g)) (range g)).trans
    (sum_le_sum (fun ell he => arc_rate hp gp (mem_range.mp he).le))
  simp only [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at sm
  have norm := div_le_div_of_nonneg_right sm (by positivity : (0:ℝ)≤2*(g:ℝ)*sqrt h)
  have eq : JK.psi h g/((g:ℝ)*sqrt h)-(c/2)*gridMean g F =
    ((∑ ell ∈ range g,JK.referenceArc h g ell)-c*sqrt h*(∑ ell ∈ range g,F ((ell:ℝ)/g)))/(2*g*sqrt h) := by
    unfold JK.psi gridMean;rw [sumEq];field_simp
  have p := (mul_le_mul_of_nonneg_left (semicircle_grid_error g gp) (by positivity : 0≤c/2))
  have e2 : |c/2*gridMean g F-Jinf|≤c/(2*g) := by
    rw [Jinf_identity,show sqrt (2/π)*(π/8)/2=c/2*(π/8) by dsimp [c];ring,
      ←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0≤c/2)]
    exact p.trans_eq (by ring)
  apply (abs_sub_le _ (c/2*gridMean g F) _).trans (add_le_add _ e2)
  rw [eq,abs_div,abs_of_pos (by positivity : 0<2*(g:ℝ)*sqrt h)]
  apply norm.trans_eq
  field_simp;norm_num

end Shellsort.F09.Rate
end
