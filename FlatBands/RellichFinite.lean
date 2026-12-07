import FlatBands.RellichSpectrum
import FlatBands.SpectralSplit

open Filter
open scoped Topology

namespace FlatBands

/-- Rellich selection for real analytic Hermitian operator families on any
finite-dimensional complex Hilbert space. -/
theorem finiteDimensional_rellichGerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] {A : ℝ → H →L[ℂ] H} {a : ℝ}
    (hA : AnalyticAt ℝ A a) (hS : ∀ᶠ t in 𝓝 a, IsSelfAdjoint (A t)) : HasRellichGerm A a := by
  apply finiteDimensional_rellichGerm_of_nonscalar_reduction _ hA hS
  intro n ih K _ _ _ _ B b hn hB hBS hns
  obtain ⟨P, hP, hproj, hrank, hcorank⟩ := exists_analytic_proper_projection hB hBS hns
  exact hasRellichGerm_of_proper_projection hB hP hBS hproj hrank hcorank
    (fun E _ _ _ _ C hsmall hC hCS => ih E C b (hn ▸ hsmall) hC hCS)

end FlatBands
