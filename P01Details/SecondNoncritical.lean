import P01Details.SecondRounding
import P01Details.SecondRoundingLimit

noncomputable section
open Filter Real
open scoped Topology
namespace Shellsort.F09Second

/-- The second-pass shift mean for arbitrary coprime gaps in the noncritical regime. -/
theorem paper_second_noncritical (N h g : ℕ → ℕ)
    (np : ∀ k, 0<N k) (hp : ∀ k, 0<h k) (gp : ∀ k, 0<g k)
    (cop : ∀ k, (h k).Coprime (g k))
    (growth : Tendsto h atTop atTop)
    (short : Tendsto (fun k => (h k:ℝ)/N k) atTop (𝓝 0))
    (gaps : Tendsto (fun k => (g k:ℝ)^2/sqrt ((N k:ℝ)*h k)) atTop (𝓝 0)) :
    Tendsto (fun k => uniformAverage (fun p : RankPlacement (N k) =>
      (gapInsertionCost (gapSort p (h k)) (g k) (gp k) : ℝ)) * g k /
      (N k*sqrt ((N k:ℝ)*h k))) atTop (𝓝 (sqrt π/8)) :=
  F09.Rate.second_rounding_limit_of_bound N h g _ np hp gp growth short gaps
    (fun k => paper_second_coarse _ _ _ (hp k) (gp k) (cop k))

end Shellsort.F09Second
end
