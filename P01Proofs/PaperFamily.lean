import P01Proofs.OptimalFamily

noncomputable section
namespace Shellsort.F09.FourPass
open Filter Real
open scoped Topology

/-- The physical quotient gaps are normalized by the real half of the array
length. This definition permits odd lengths and both actual counters. -/
def paperCoordinates (n H G : ℕ) : ℝ × ℝ :=
  ((H:ℝ)/sqrt ((n:ℝ)/2), (G:ℝ)/sqrt (sqrt ((n:ℝ)/2)))

def shortCoordinates (n H G : ℕ) : ℝ × ℝ :=
  ((H:ℝ)/sqrt (n/2:ℕ), (G:ℝ)/sqrt (sqrt (n/2:ℕ)))

private theorem frac_gap {H x y : ℝ} (h0 : 0≤H) (xp : 0<x) (xy : x≤y)
    (budget : H*(y-x)≤4*y) : |H/x-H/y| ≤ 4/x := by
  have yp := xp.trans_le xy
  rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left h0 xp xy))]
  rw [div_sub_div _ _ xp.ne' yp.ne',div_le_div_iff₀ (mul_pos xp yp) xp]
  have e := mul_le_mul_of_nonneg_right budget xp.le
  linarith only [e]

private theorem rounded_gap {n H G : ℕ} (nn : 2≤n) (lh : H≤n) (lg : G≤n) :
    dist (shortCoordinates n H G) (paperCoordinates n H G) ≤
      4/sqrt (n/2:ℕ)+4/sqrt (sqrt (n/2:ℕ)) := by
  let m : ℝ := (n/2:ℕ)
  let z : ℝ := (n:ℝ)/2
  let u := sqrt m
  let v := sqrt z
  let x := sqrt u
  let y := sqrt v
  have m1 : 1≤m := by dsimp [m]; exact_mod_cast (show 1≤n/2 by omega)
  have zz : m≤z := by dsimp [m,z]; exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show n/2*2≤n by omega))
  have zSmall : z≤m+1 := by dsimp [m,z]; exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show n≤(n/2+1)*2 by omega))
  have up : 0<u := sqrt_pos.mpr (by linarith)
  have xp : 0<x := sqrt_pos.mpr up
  have uv : u≤v := sqrt_le_sqrt zz
  have xy : x≤y := sqrt_le_sqrt uv
  have U : u^2=m := Real.sq_sqrt (by linarith)
  have V : v^2=z := Real.sq_sqrt (by linarith)
  have X : x^2=u := Real.sq_sqrt up.le
  have Y : y^2=v := Real.sq_sqrt (up.trans_le uv).le
  have X4 : x^4=m := by rw [show (4:ℕ)=2*2 by decide,pow_mul,X,U]
  have Y4 : y^4=z := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Y,V]
  have N : (n:ℝ)≤4*m := by dsimp [z] at zSmall; linarith only [m1,zSmall]
  have a : u*(v-u)≤1 := by nlinarith only [U,V,zSmall,mul_nonneg (sub_nonneg.mpr uv) (up.trans_le uv).le]
  have b : x^3*(y-x) ≤ 1 := by
    have e := mul_nonneg (sub_nonneg.mpr xy) (show 0≤y^3+y^2*x+y*x^2 by positivity)
    nlinarith only [e,X4,Y4,zSmall]
  have Hcap : (H:ℝ)≤4*u^2 := (show (H:ℝ)≤n by exact_mod_cast lh).trans (by simpa only [U] using N)
  have Gcap : (G:ℝ)≤4*x^4 := (show (G:ℝ)≤n by exact_mod_cast lg).trans (by simpa only [X4] using N)
  have a' : |(H:ℝ)/u-H/v| ≤ 4/u := frac_gap (Nat.cast_nonneg _) up uv (by
    have d := mul_le_mul_of_nonneg_right Hcap (sub_nonneg.mpr uv)
    have e := mul_le_mul_of_nonneg_left a up.le
    nlinarith only [d,e,uv])
  have b' : |(G:ℝ)/x-G/y| ≤ 4/x := frac_gap (Nat.cast_nonneg _) xp xy (by
    have d := mul_le_mul_of_nonneg_right Gcap (sub_nonneg.mpr xy)
    have e := mul_le_mul_of_nonneg_left b xp.le
    nlinarith only [d,e,xy])
  change max |(H:ℝ)/u-H/v| |(G:ℝ)/x-G/y| ≤ 4/u+4/x
  exact max_le (a'.trans (le_add_of_nonneg_right (by positivity))) (b'.trans (le_add_of_nonneg_left (by positivity)))

/-- A unit rounding error in class size is negligible for all physical gaps
up to n, without a near-optimality or bounded-shape hypothesis. -/
theorem paper_rounding {N H G : ℕ→ℕ} (grow : Tendsto N atTop atTop)
    (hH : ∀ i,H i≤N i) (hG : ∀ i,G i≤N i) :
    Tendsto (fun i => dist (shortCoordinates (N i) (H i) (G i)) (paperCoordinates (N i) (H i) (G i))) atTop (𝓝 0) := by
  have m : Tendsto (fun i => ((N i/2:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (quotient_grows grow (by decide : 0<2))
  have u := Real.tendsto_sqrt_atTop.comp m
  have x := Real.tendsto_sqrt_atTop.comp u
  have first : Tendsto (fun i => 4/sqrt (N i/2:ℕ)) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop u
  have second : Tendsto (fun i => 4/sqrt (sqrt (N i/2:ℕ))) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop x
  have e := first.add second
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by simpa only [add_zero] using e)
  filter_upwards [grow.eventually_ge_atTop 2] with i hi
  exact rounded_gap hi (hH i) (hG i)

private theorem shape_rounding_iff {N H G : ℕ→ℕ} (grow : Tendsto N atTop atTop)
    (hH : ∀ i,H i≤N i) (hG : ∀ i,G i≤N i) :
    Tendsto (fun i => Metric.infDist (shortCoordinates (N i) (H i) (G i)) optimalShapes) atTop (𝓝 0) ↔
    Tendsto (fun i => Metric.infDist (paperCoordinates (N i) (H i) (G i)) optimalShapes) atTop (𝓝 0) := by
  let A i := shortCoordinates (N i) (H i) (G i)
  let B i := paperCoordinates (N i) (H i) (G i)
  have near : Tendsto (fun i => dist (Metric.infDist (A i) optimalShapes) (Metric.infDist (B i) optimalShapes))
      atTop (𝓝 0) := squeeze_zero (fun _ => dist_nonneg) (fun i => by
    simpa only [NNReal.coe_one,one_mul] using (Metric.lipschitz_infDist_pt optimalShapes).dist_le_mul (A i) (B i))
    (paper_rounding grow hH hG)
  exact ⟨fun a => a.congr_dist near,fun b => b.congr_dist (near.congr fun _ => dist_comm ..)⟩

private theorem short_legal_of_near {N H G : ℕ→ℕ} (grow : Tendsto N atTop atTop)
    (near : Tendsto (fun i => Metric.infDist (shortCoordinates (N i) (H i) (G i)) optimalShapes) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,H i<N i/2 := by
  have comp := optimalShapes_compact actual_threePass_critical_law
  have non := optimalShapes_nonempty actual_threePass_critical_law (divisorSeparation_of_quadrature verifiedQuadratureBounds)
  obtain ⟨M,cap⟩ := (comp.image (f:=Prod.fst) continuous_fst).bddAbove
  have m : Tendsto (fun i => ((N i/2:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (quotient_grows grow (by decide : 0<2))
  have u := Real.tendsto_sqrt_atTop.comp m
  filter_upwards [near.eventually_lt_const (by norm_num : (0:ℝ)<1),u.eventually_gt_atTop (M+1),
    grow.eventually_ge_atTop 2] with i close large npos
  let p := shortCoordinates (N i) (H i) (G i)
  obtain ⟨q,mem,closeDist⟩ := (Metric.infDist_lt_iff non).mp close
  have c : q.1≤M := cap ⟨q,mem,rfl⟩
  have coord : |p.1-q.1|≤dist p q := le_max_left _ _
  have p1 := (abs_lt.mp (coord.trans_lt closeDist)).2
  have gt : M+1<sqrt (N i/2:ℕ) := large
  have pos : 0<sqrt (N i/2:ℕ) := sqrt_pos.mpr (by exact_mod_cast (show 0<N i/2 by omega))
  have upper : (H i:ℝ)/sqrt (N i/2:ℕ)<sqrt (N i/2:ℕ) := by
    change p.1<_
    linarith only [c,p1,gt]
  have fin := (div_lt_iff₀ pos).mp upper
  rw [←sq,Real.sq_sqrt (Nat.cast_nonneg _)] at fin
  exact_mod_cast fin

private theorem word_families {N D : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    (lo : ∀ i,4≤N i/2) (hd : ∀ i, 2≤D i) (b : Bool)
    (w : ∀ i, LegalThreePassPair (maxClass (N i) (D i) (by have := hd i; omega))) :
    Tendsto (fun i => liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i))
        atTop (𝓝 (coefficient 2)) ↔
    (∀ᶠ i in atTop, D i=2 ∧ Nat.gcd (w i).val.1.val (w i).val.2.val=1) ∧
      Tendsto (fun i => Metric.infDist (paperCoordinates (N i) (w i).val.1.val (w i).val.2.val) optimalShapes)
        atTop (𝓝 0) := by
  let H i := (w i).val.1.val
  let G i := (w i).val.2.val
  have bound i : H i≤N i := by
    have dp : 0<D i := by have := hd i; omega
    have e := (legal_scaled_iff dp).mpr (w i).val.1.isLt
    exact (Nat.le_mul_of_pos_left (H i) dp).trans e.le
  have rd := shape_rounding_iff grow bound (fun i => (w i).property.2.le.trans (bound i))
  rw [verified_lift_families grow lo hd b w]
  constructor
  · rintro ⟨v,agree,gcd,near⟩
    refine ⟨?_,rd.mp (near.congr' ?_)⟩
    · filter_upwards [agree,gcd] with i e d
      exact ⟨e.1,by rw [e.2.1,e.2.2]; exact d⟩
    · filter_upwards [agree] with i e
      change Metric.infDist (coordinates (v i)) optimalShapes = Metric.infDist (shortCoordinates (N i) (w i).val.1.val (w i).val.2.val) optimalShapes
      rw [e.2.1,e.2.2]; rfl
  · rintro ⟨gd,near⟩
    have sc := rd.mpr near
    have legal := short_legal_of_near grow sc
    let v i : LegalThreePassPair (N i/2) := if q : H i<N i/2 then
      ⟨(⟨H i,q⟩,⟨G i,(w i).property.2.trans q⟩),(w i).property⟩ else
      ⟨(⟨3,by have := lo i; omega⟩,⟨2,by have := lo i; omega⟩),by change 2≤2; decide,by change 2<3; decide⟩
    have agree : ∀ᶠ i in atTop, D i=2 ∧ H i=(v i).val.1.val ∧ G i=(v i).val.2.val := by
      filter_upwards [gd,legal] with i e l
      exact ⟨e.1,by simp [v,l],by simp [v,l]⟩
    refine ⟨v,agree,?_,sc.congr' ?_⟩
    · filter_upwards [gd,agree] with i e a
      change Nat.gcd _ _=1
      rw [←a.2.1,←a.2.2]
      exact e.2
    · filter_upwards [agree] with i e
      change Metric.infDist (shortCoordinates (N i) (H i) (G i)) optimalShapes = _
      rw [e.2.1,e.2.2]; rfl

/-- Necessary and sufficient conditions for an arbitrary family of legal
physical words (dH,dG,d,1) to attain the optimal four-pass coefficient.
The second coordinate also uses the real half-size on odd inputs. -/
theorem paper_optimal_four_pass_families {N D : ℕ → ℕ} (grow : Tendsto N atTop atTop)
    (hd : ∀ i,2≤D i) (b : Bool)
    (w : ∀ i, LegalThreePassPair (maxClass (N i) (D i) (by have := hd i; omega))) :
    Tendsto (fun i => liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i))
        atTop (𝓝 (coefficient 2)) ↔
    (∀ᶠ i in atTop, D i=2 ∧ Nat.gcd (w i).val.1.val (w i).val.2.val=1) ∧
      Tendsto (fun i => Metric.infDist (paperCoordinates (N i) (w i).val.1.val (w i).val.2.val) optimalShapes)
        atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (grow.eventually_ge_atTop 8)
  have grow' := grow.comp (tendsto_add_atTop_nat k)
  have use := word_families (N:=fun i => N (i+k)) (D:=fun i => D (i+k)) grow'
    (fun i => by have := hk (i+k) (by omega); omega) (fun i => hd (i+k)) b (fun i => w (i+k))
  have eventual (p : ℕ→Prop) : (∀ᶠ i in atTop,p (i+k)) ↔ ∀ᶠ i in atTop,p i := by
    change (∀ᶠ i in map (fun i : ℕ => i+k) atTop,p i) ↔ _
    rw [map_add_atTop_eq_nat]
  let F i := liftedMean (by have := hd i; omega : 0<D i) b (w i)/sizeScale (N i)
  let P i := D i=2 ∧ Nat.gcd (w i).val.1.val (w i).val.2.val=1
  let S i := Metric.infDist (paperCoordinates (N i) (w i).val.1.val (w i).val.2.val) optimalShapes
  change Tendsto F atTop (𝓝 (coefficient 2)) ↔ (∀ᶠ i in atTop,P i) ∧ Tendsto S atTop (𝓝 0)
  rw [←tendsto_add_atTop_iff_nat (f:=F) k,←eventual P,←tendsto_add_atTop_iff_nat (f:=S) k]
  exact use

end Shellsort.F09.FourPass
