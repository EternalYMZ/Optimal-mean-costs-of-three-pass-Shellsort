import P01Proofs.RaggedLimit
import Shellsort.NaturalFamily

noncomputable section
namespace Shellsort.F09.FourPass
open Real Filter
open scoped Topology

/-- The executable integer fourth root in each residue-class table agrees
with the floor at the unrounded real size n/d. -/
theorem fourth_root_real (n d : ℕ) (dp : 0<d) :
    ⌊sqrt (sqrt ((n:ℝ)/d))⌋₊ = fourthRoot (n/d) := by
  let q := fourthRoot (n/d)
  let x := (n:ℝ)/d
  let u := sqrt (sqrt x)
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have xp : 0≤x := by dsimp [x]; positivity
  have u4 : u^4=x := by
    rw [show u^4=(u^2)^2 by ring,show u^2=sqrt x from sq_sqrt (sqrt_nonneg _),sq_sqrt xp]
  have spec := fourthRoot_spec (n/d)
  have lo : (q:ℝ)^4≤x := (le_div_iff₀ dr).mpr (by exact_mod_cast (Nat.le_div_iff_mul_le dp).mp spec.1)
  have hi : x<((q:ℝ)+1)^4 := (div_lt_iff₀ dr).mpr (by exact_mod_cast (Nat.div_lt_iff_lt_mul dp).mp spec.2)
  apply (Nat.floor_eq_iff (sqrt_nonneg _)).mpr
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 4≠0) (sqrt_nonneg _) (lo.trans_eq u4.symm),
    lt_of_pow_lt_pow_left₀ 4 (by positivity) (u4.trans_lt hi)⟩

def historicalWord (n : ℕ) (hn : 16≤n) : LegalThreePassPair n :=
  let h := natural_gap_legal n hn
  ⟨(⟨fourthRoot n^2+1,h.2.2⟩,⟨fourthRoot n,h.2.1.trans h.2.2⟩),h.1,h.2.1⟩

theorem historical_scales {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) (hn : ∀ i, 16≤N i) :
    Tendsto (fun i => scaleA (historicalWord (N i) (hn i))) atTop (𝓝 1) ∧
    Tendsto (fun i => scaleB (historicalWord (N i) (hn i))) atTop (𝓝 1) := by
  let s i := sqrt (N i:ℝ)
  let v i := sqrt (s i)
  have sg : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have vg : Tendsto v atTop atTop := tendsto_sqrt_atTop.comp sg
  have floor (i) : ⌊v i⌋₊=fourthRoot (N i) := by simpa [v,s] using fourth_root_real (N i) 1 (by decide)
  have bl : Tendsto (fun i => (fourthRoot (N i):ℝ)/v i) atTop (𝓝 1) := by
    have T := (tendsto_nat_floor_div_atTop (R:=ℝ)).comp vg
    exact T.congr fun i => by dsimp only [Function.comp_apply]; rw [floor]
  have one : Tendsto (fun i => 1/s i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sg
  refine ⟨?_,bl⟩
  have lim := (bl.mul bl).add one
  rw [one_mul,add_zero] at lim
  refine lim.congr fun i => ?_
  change (fourthRoot (N i):ℝ)/v i*((fourthRoot (N i):ℝ)/v i)+1/s i=((fourthRoot (N i)^2+1:ℕ):ℝ)/s i
  push_cast
  rw [show s i=(v i)^2 from (sq_sqrt (sqrt_nonneg (N i:ℝ))).symm]
  ring

theorem historical_three_limit {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) (hn : ∀ i, 16≤N i) (b : Bool) :
    Tendsto (fun i => pairThreeMean b (historicalWord (N i) (hn i))/sizeScale (N i)) atTop (𝓝 (K 1 1 1)) := by
  obtain ⟨a,z⟩ := historical_scales grow hn
  cases b
  · exact actual_threePass_critical_law N _ 1 1 1 grow (by decide) one_pos one_pos
      (Eventually.of_forall (fun i => natural_gap_coprime _)) a z
  · exact fixed_divisor_comparison_limit actual_threePass_critical_law N _ 1 1 1 grow (by decide) one_pos one_pos
      (Eventually.of_forall (fun i => natural_gap_coprime _)) a z

theorem historical_four_limit {N : ℕ → ℕ} (grow : Tendsto N atTop atTop) (hn : ∀ i, 16≤N i/2) (b : Bool) :
    Tendsto (fun i => quotientLift (by decide : 0<2) b (historicalWord (N i/2) (hn i))/sizeScale (N i))
      atTop (𝓝 ((K 1 1 1+c)/sqrt 2)) := by
  have mg : Tendsto (fun i => N i/2) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [grow.eventually_ge_atTop (k*2)] with i hi
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hi
  obtain ⟨a,z⟩ := historical_scales mg hn
  have res := ragged_critical_limit grow (by decide : 0<2) b _ (by decide : 0<1) one_pos one_pos
    (Eventually.of_forall (fun i => (show divisor (historicalWord (N i/2) (hn i))=1 from natural_gap_coprime _))) a z
  convert res using 3
  dsimp [finalCoefficient,c]
  norm_num
  ring

end Shellsort.F09.FourPass
end
