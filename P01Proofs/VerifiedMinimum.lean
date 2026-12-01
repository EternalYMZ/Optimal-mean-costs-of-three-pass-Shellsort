import P01Proofs.MinimumTransfer
import P01Proofs.DivisorTwoAttainment
import Shellsort.F09NoncoprimeCost

noncomputable section
namespace Shellsort.F09.Rate
open Real FourPass Filter
open scoped Topology

/-- The two unrestricted finite optima each have additive O(n^{5/4}) error. -/
theorem verified_unrestricted_rate :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : 16≤n) (b : Bool),
      |threeMinimum n hn b-kappa*((n:ℝ)*sqrt n)|≤C*((n:ℝ)*sqrt (sqrt n)) := by
  classical
  obtain ⟨a,b,ap,bp,att,floor⟩ := verified_global_scale_minimum
  obtain ⟨C,cp,bound⟩ := fixed_minimum_rate 1 (by decide) ap bp att (floor 1 (by decide))
  obtain ⟨N,coprime⟩ := verified_exact_minimizers_coprime
  refine ⟨C,cp,?_⟩
  filter_upwards [bound,eventually_ge_atTop N] with n cost large
  intro hn t
  have fallback : LegalThreePassPair n :=
    ⟨(⟨3,by omega⟩,⟨2,by omega⟩),by change 2≤2; decide,by change 2<3; decide⟩
  obtain ⟨w,_,opt⟩ := Finset.exists_min_image Finset.univ (pairThreeMean t) ⟨fallback,Finset.mem_univ _⟩
  have best (v : LegalThreePassPair n) := opt v (Finset.mem_univ _)
  have eq := threeMin_eq hn t w best
  have div := coprime n large hn w (by cases t
                                       · exact Or.inl eq.symm
                                       · exact Or.inr eq.symm)
  rw [eq]
  exact cost w t div (fun v _ => best v)

private def noncoprimeWords (n : ℕ) := (Finset.univ : Finset (LegalThreePassPair n)).filter (fun w => 2≤divisor w)

private theorem noncoprime_nonempty {n : ℕ} (hn : 5≤n) : (noncoprimeWords n).Nonempty := by
  let w : LegalThreePassPair n := ⟨(⟨4,by omega⟩,⟨2,by omega⟩),by change 2≤2; decide,by change 2<4; decide⟩
  exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change 2≤Nat.gcd 4 2; decide⟩⟩

/-- The separate minimum over all legal pairs with gcd at least two. -/
def noncoprimeMinimum (n : ℕ) (hn : 5≤n) (b : Bool) : ℝ :=
  (noncoprimeWords n).inf' (noncoprime_nonempty hn) (pairThreeMean b)

theorem verified_noncoprime_rate :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : 5≤n) (b : Bool),
      |noncoprimeMinimum n hn b-kappaTwo*((n:ℝ)*sqrt n)|≤C*((n:ℝ)*sqrt (sqrt n)) := by
  classical
  obtain ⟨a,b,ap,bp,att,floor⟩ := divisor_two_attained.2
  obtain ⟨C,cp,bound⟩ := fixed_minimum_rate 2 (by decide) ap bp att floor
  obtain ⟨N,two⟩ := verified_noncoprime_minimizers_divisor_two
  refine ⟨C,cp,?_⟩
  filter_upwards [bound,eventually_ge_atTop N] with n cost large
  intro hn t
  obtain ⟨w,mem,eq⟩ := Finset.exists_mem_eq_inf' (noncoprime_nonempty hn) (pairThreeMean t)
  change noncoprimeMinimum n hn t=pairThreeMean t w at eq
  have best (v : LegalThreePassPair n) (nc : 2≤divisor v) :
      pairThreeMean t w≤pairThreeMean t v := by
    rw [←eq]
    have memv : v∈noncoprimeWords n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nc⟩
    exact Finset.inf'_le (pairThreeMean t) memv
  have div := two n large w (Finset.mem_filter.mp mem).2 (by cases t
                                                             · exact Or.inl best
                                                             · exact Or.inr best)
  rw [eq]
  exact cost w t div (fun v vd => best v vd.ge)

end Shellsort.F09.Rate
end
