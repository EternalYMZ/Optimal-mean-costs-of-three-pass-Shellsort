import P01Details.SharpDrift
import P01Proofs.PhysicalDrift

noncomputable section
namespace Shellsort.JK.FirstError
open Finset
open scoped BigOperators

private def expectation (N : ℕ) (r : ℝ) (F : ℕ → ℝ) :=
  mean (bernoulliVectorWeight r N) (fun z => F (bitCount z))

/-- Changing one binomial success probability changes the expectation of a
1-Lipschitz count reward by at most the change of its mean. -/
private theorem binomial_lipschitz (N : ℕ) {r q : ℝ} (hr : r∈Set.Icc 0 1) (hq : q∈Set.Icc 0 1)
    (F : ℕ→ℝ) (lip : ∀ k, |F (k+1)-F k|≤1) :
    expectation N r F - expectation N q F ≤ (N:ℝ)*|r-q| := by
  induction N generalizing F with
  | zero => simp [expectation,bernoulliVectorWeight,productWeight,mean]
  | succ N ih =>
    let G := fun k => F (k+1)
    let a := expectation N q F
    let b := expectation N q G
    have step : |b-a|≤1 := by
      change |mean _ _ - mean _ _| ≤ 1
      rw [←mean_sub]
      apply (abs_sum_le_sum_abs ..).trans
      have sum := sum_le_sum (s:=univ) (fun z _ => mul_le_mul_of_nonneg_left (lip (bitCount z)) (bernoulliVectorWeight_nonneg q hq N z))
      simpa [abs_mul,abs_of_nonneg (bernoulliVectorWeight_nonneg q hq N _),bernoulliVectorWeight_sum] using sum
    have e := mul_le_mul_of_nonneg_left (ih F lip) (sub_nonneg.mpr hr.2)
    have f := mul_le_mul_of_nonneg_left (ih G (fun k => lip (k+1))) hr.1
    have delta : (r-q)*(b-a)≤|r-q| := (le_abs_self _).trans (by rw [abs_mul];simpa using mul_le_mul_of_nonneg_left step (abs_nonneg (r-q)))
    change expectation (N+1) r F-expectation (N+1) q F≤_
    unfold expectation
    rw [bernoulli_count_succ_mean,bernoulli_count_succ_mean]
    change (1-r)*expectation N r F+r*expectation N r G-((1-q)*a+q*b) ≤ _
    change (1-r)*(expectation N r F-a)≤_ at e
    change r*(expectation N r G-b)≤_ at f
    push_cast
    linarith only [e,f,delta]

/-- The heterogeneous Bernoulli count can cost at most the absolute drift of
its mean above the homogeneous binomial, for every real absolute-value center. -/
theorem bernoulli_loss_le_drift {N : ℕ} (p : Fin N → ℝ) {q : ℝ}
    (hp : ∀ s, p s∈Set.Icc 0 1) (hq : q∈Set.Icc 0 1) (K : ℝ) :
    mean (productWeight (fun s => bernoulliWeight (p s))) (fun z => |(bitCount z:ℝ)-K|) ≤
      mean (bernoulliVectorWeight q N) (fun z => |(bitCount z:ℝ)-K|) + |∑ s,(p s-q)| := by
  by_cases z : N=0
  · subst N; simp [mean,bernoulliVectorWeight,productWeight]
  have np : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
  let r := (∑ s,p s)/(N:ℝ)
  let F := fun k : ℕ => |(k:ℝ)-K|
  have hr : r∈Set.Icc 0 1 := ⟨div_nonneg (sum_nonneg (fun s _ => (hp s).1)) np.le,
    (div_le_one np).mpr ((sum_le_sum (fun s _ => (hp s).2)).trans_eq (by simp))⟩
  have eq : ∑ s, p s = (N:ℝ)*r := by dsimp [r]; field_simp
  have cv := bernoulli_convex_order p r hp hr eq F (by
    intro k
    have mid := abs_add_le ((k:ℝ)-K) ((k:ℝ)+2-K)
    rw [show (k:ℝ)-K+(k+2-K)=2*(k+1-K) by ring,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at mid
    dsimp [F];push_cast;linarith only [mid])
  have d := binomial_lipschitz N hr hq F (fun k => by
    apply (abs_abs_sub_abs_le _ _).trans
    simp [Nat.cast_add,sub_sub_sub_cancel_right])
  have drift : |∑ s,(p s-q)|=(N:ℝ)*|r-q| := by
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,eq,←mul_sub,abs_mul,abs_of_nonneg np.le]
  rw [drift]
  change _ ≤ expectation N q F+_
  change _ ≤ expectation N r F at cv
  linarith only [cv,d]
end Shellsort.JK.FirstError
end
