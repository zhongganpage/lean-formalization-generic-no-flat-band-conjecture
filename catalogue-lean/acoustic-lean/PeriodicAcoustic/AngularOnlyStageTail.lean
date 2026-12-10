import PeriodicAcoustic.Class20GlobalStageFloorTail
import PeriodicAcoustic.Class20RetainedShiftWord
import PeriodicAcoustic.Class70OpticalStripPrimitive

/-! An angular collar controls the retained words of a stage on the
whole real axial line. The corresponding Lie and Neumann floor tail
has the angular-scale exponent. -/

noncomputable section

open Set
open PeriodicAcoustic.Class70

namespace PeriodicAcoustic

/-- A retained word stays in the product of the full axial strip and
the protected angular collar. Its axial labels are unrestricted. -/
theorem wholeAxial_angularRetainedWord_mem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {z : ℂ × E} {w : ℝ} (hz : z.1 ∈ opticalStrip w)
    (short : List (ℝ × E)) (long : ℝ × E) (N : ℕ)
    {h κ K C a : ℝ} (hh : 0 < h) (hκ : 0 < κ) (hK : 0 < K)
    (hC : 6*Real.pi ≤ C) (ha : 0 ≤ a)
    (hN : (N : ℝ) ≤ a/(C*h*(κ*K))) (hShort : short.length ≤ 2*N)
    (hBound : ∀ g ∈ short, ‖g.2‖ ≤ κ*K) (hLong : ‖long.2‖ ≤ a/(C*h))
    (hBall : Metric.closedBall z.2 a ⊆ U) :
    (z.1-((2*Real.pi*h*((short.map Prod.fst).sum+long.1) : ℝ) : ℂ),
      z.2-((2*Real.pi*h) : ℝ) • ((short.map Prod.snd).sum+long.2)) ∈ opticalStrip w ×ˢ U := by
  refine ⟨?_,?_⟩
  · simpa only [opticalStrip,mem_ofPred_eq,Complex.sub_im,Complex.ofReal_im,sub_zero] using hz
  · apply Class20.retainedShiftWord_mem_collar (short.map Prod.snd) long.2 N
      hh (mul_pos hκ hK) hC ha hN (by simpa only [List.length_map] using hShort)
      ?_ hLong hBall
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    exact hBound g hg

/-- With angular tag size bounded by κK and angular margin a₀/P,
the exact bounded-operator stage is approximated by its Lie and
Neumann polynomials with exponent c/(hκP). -/
theorem norm_angularOnlyExactStage_sub_polynomial_le_at_floor
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (A S T : H →L[ℂ] H) (h κ K C a₀ P : ℝ)
    (hh : 0 < h) (hκ : 0 < κ) (hK : 0 < K) (hC : 0 < C) (hP : 0 < P)
    (hS : ‖S‖ ≤ a₀*Real.log 2/(8*C*(κ*K)*P)) (hT : ‖T‖ ≤ 1/2) :
    let N := ⌊(a₀/P)/(C*h*(κ*K))⌋₊
    let X : H →L[ℂ] H := (h : ℂ)⁻¹ • S
    ‖Class20.exactNormalFormStage A S T h-
        Class20.conjugationPolynomial X A N*Class20.rightNeumannPolynomial T N‖ ≤
      4*‖A‖*Real.exp (-((a₀*Real.log 2/(2*C*K))/(h*κ*P))) := by
  have hReserve : ‖S‖ ≤ (a₀/P)*Real.log 2/(8*C*(κ*K)) := hS.trans_eq (by
    field_simp [hC.ne',hκ.ne',hK.ne',hP.ne'])
  have hExponent : (a₀/P)*Real.log 2/(2*C*h*(κ*K)) =
      (a₀*Real.log 2/(2*C*K))/(h*κ*P) := by
    field_simp [hh.ne',hC.ne',hκ.ne',hK.ne',hP.ne']
  simpa only [hExponent] using Class20.norm_exactNormalFormStage_sub_polynomial_le_at_floor
    A S T h (κ*K) C (a₀/P) hh (mul_pos hκ hK) hC hReserve hT


end PeriodicAcoustic
