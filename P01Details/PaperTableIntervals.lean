import P01Details.PaperTableJ1d2
import P01Details.PaperTableJ3d2
import P01Details.PaperTableJ3d4
import P01Details.PaperTableJ7d4
import P01Details.PaperTableJ2
import P01Details.PaperTableJ5d4
import P01Details.PaperTableJ3
import P01Details.PaperTableJ11d8
import P01Details.PaperTableJ5
import P01Details.PaperTableJ23d16
import P01Details.PaperTableJ10
import P01Details.PaperTableJ291d200
import P01Proofs.HistoricalUpper
import Shellsort.F09WitnessUpper
import Shellsort.F09CertificateLowerJ1d2
import Shellsort.F09CertificateLowerJ3d2
import Shellsort.F09CertificateLowerJ3d4
import Shellsort.F09CertificateLowerJ7d4
import Shellsort.F09CertificateLowerJ1
import Shellsort.F09CertificateLowerJ2
import Shellsort.F09CertificateLowerJ5d4
import Shellsort.F09CertificateLowerJ3
import Shellsort.F09CertificateLowerJ11d8
import Shellsort.F09CertificateLowerJ5
import Shellsort.F09CertificateLowerJ23d16
import Shellsort.F09CertificateLowerJ10

namespace Shellsort.F09.PaperTable

/-- Both outward-rounded endpoints of all thirteen printed quadrature intervals. -/
theorem certified_table :
    ((15594707:ℝ)/100000000 ≤ J (1/((1/2:ℝ)^2)) ∧ J (1/((1/2:ℝ)^2)) ≤ (15595780:ℝ)/100000000) ∧
    ((14934488:ℝ)/100000000 ≤ J (1/((3/2:ℝ)^2)) ∧ J (1/((3/2:ℝ)^2)) ≤ (14936727:ℝ)/100000000) ∧
    ((15503096:ℝ)/100000000 ≤ J (1/((3/4:ℝ)^2)) ∧ J (1/((3/4:ℝ)^2)) ≤ (15504606:ℝ)/100000000) ∧
    ((14622049:ℝ)/100000000 ≤ J (1/((7/4:ℝ)^2)) ∧ J (1/((7/4:ℝ)^2)) ≤ (14625674:ℝ)/100000000) ∧
    ((15369822:ℝ)/100000000 ≤ J (1/((1:ℝ)^2)) ∧ J (1/((1:ℝ)^2)) ≤ (15371270:ℝ)/100000000) ∧
    ((14268394:ℝ)/100000000 ≤ J (1/((2:ℝ)^2)) ∧ J (1/((2:ℝ)^2)) ≤ (14271834:ℝ)/100000000) ∧
    ((15183639:ℝ)/100000000 ≤ J (1/((5/4:ℝ)^2)) ∧ J (1/((5/4:ℝ)^2)) ≤ (15186000:ℝ)/100000000) ∧
    ((12800974:ℝ)/100000000 ≤ J (1/((3:ℝ)^2)) ∧ J (1/((3:ℝ)^2)) ≤ (12808079:ℝ)/100000000) ∧
    ((15067422:ℝ)/100000000 ≤ J (1/((11/8:ℝ)^2)) ∧ J (1/((11/8:ℝ)^2)) ≤ (15069717:ℝ)/100000000) ∧
    ((10618262:ℝ)/100000000 ≤ J (1/((5:ℝ)^2)) ∧ J (1/((5:ℝ)^2)) ≤ (10637950:ℝ)/100000000) ∧
    ((15003016:ℝ)/100000000 ≤ J (1/((23/16:ℝ)^2)) ∧ J (1/((23/16:ℝ)^2)) ≤ (15005285:ℝ)/100000000) ∧
    ((7830839:ℝ)/100000000 ≤ J (1/((10:ℝ)^2)) ∧ J (1/((10:ℝ)^2)) ≤ (7902405:ℝ)/100000000) ∧
    ((14984238:ℝ)/100000000 ≤ J (1/((291/200:ℝ)^2)) ∧ J (1/((291/200:ℝ)^2)) ≤ (14986499:ℝ)/100000000) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have bound := Quad.LowerJ1d2.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J1d2.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ3d2.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J3d2.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ3d4.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J3d4.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ7d4.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J7d4.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ1.knot
    norm_num at bound ⊢
    exact bound
  · have bound := Historical.J_one_upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ2.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J2.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ5d4.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J5d4.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ3.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J3.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ11d8.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J11d8.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ5.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J5.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ23d16.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J23d16.upper
    norm_num at bound ⊢
    exact bound
  · have bound := Quad.LowerJ10.knot
    norm_num at bound ⊢
    exact bound
  · have bound := J10.upper
    norm_num at bound ⊢
    exact bound
  · have bound := J291d200.lower
    norm_num at bound ⊢
    exact bound
  · have bound := witness_upper
    norm_num at bound ⊢
    exact bound

end Shellsort.F09.PaperTable
