import PeriodicAcoustic.Class37SchrodingerBadPhaseMeasure
import PeriodicAcoustic.Class37TransversePhasePeriodicity

/-! Uniform finite panels of shifted transverse Schrödinger phases. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal
namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- One common radius works for every panel of the given cardinality,
with arbitrary phase shifts and arbitrary energy centers. -/
theorem exists_uniform_transverseSchrodinger_phase_panel {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) :
    ∃ g > 0, ∀ (offset : ι → TransversePhase) (center : ι → ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ i, ∀ E ∈ Icc (center i-g) (center i+g),
        ¬ TransverseSchrodingerPresent M V hV (b+offset i) E := by
  apply exists_uniform_transverseSchrodinger_phase_avoidance M V hV
    (schrodingerBadPhases_measurable M hMsym ha hell V hV)
  intro ε hε
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδtop : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨g,hg,hgaps⟩ := exists_uniform_schrodingerBadPhases_measure_lt M hMsym ha hell V hV
    (ENNReal.toReal_pos hδ.ne' hδtop)
  refine ⟨g,hg,fun E => ?_⟩
  exact (hgaps E g ⟨hg.le,le_rfl⟩).trans_le ((ENNReal.ofReal_toReal hδtop).le.trans (min_le_left _ _))

/-- The linked phases of all retained axial labels are omitted in one
common closed band, uniformly in the slope and the energy center. -/
theorem exists_uniform_transverseSchrodinger_axial_panel
    (N : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) :
    ∃ g > 0, ∀ (c : TransversePhase) (e : ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ (n : ℤ), -(N : ℤ) ≤ n → n ≤ N →
        ∀ E ∈ Icc (e-g) (e+g),
          ¬ TransverseSchrodingerPresent M V hV
            (b+((2*Real.pi*(n : ℝ)) • c)) E := by
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  obtain ⟨g,hg,hu⟩ := exists_uniform_transverseSchrodinger_phase_panel (ι := J) M hMsym ha hell V hV
  refine ⟨g,hg,fun c e => ?_⟩
  obtain ⟨b,hb,h⟩ := hu (fun j => (2*Real.pi*(j.1 : ℝ)) • c) (fun _ => e)
  exact ⟨b,hb,fun n hn₀ hn₁ E hE => h ⟨n,Finset.mem_Icc.mpr ⟨hn₀,hn₁⟩⟩ E hE⟩

end PeriodicAcoustic.Class37
