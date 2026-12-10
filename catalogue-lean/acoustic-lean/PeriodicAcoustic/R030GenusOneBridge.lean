import PeriodicAcoustic.R030PeriodicConnection

/-! Applying the regular-zero degree formula and the genus-one index bound
to the literal periodic Pauli line. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Remark030

/-- The data needed to compute the first Chern number of a complex line
from a section with exactly one oriented regular zero. -/
structure PositiveRegularSectionZero (P : Position → MagneticMatrix) where
  sectionVal : MagneticSection
  localFrame : MagneticSection
  localCoefficient : Position → Position
  zero : Position
  sectionSmooth : ∀ i, ContDiff ℝ ⊤ (fun p => sectionVal p i)
  sectionPeriodic : LatticePeriodic sectionVal
  sectionInLine : ∀ p, (P p).mulVec (sectionVal p) = sectionVal p
  frameSmooth : ∀ i, ContDiff ℝ ⊤ (fun p => localFrame p i)
  frameInLine : ∀ p, (P p).mulVec (localFrame p) = localFrame p
  frameValid : ∀ᶠ p in nhds zero, localFrame p ≠ 0 ∧
    sectionVal p = (((localCoefficient p).1 : ℂ) + Complex.I * ((localCoefficient p).2 : ℂ)) •
      localFrame p
  uniqueZero : {p ∈ fundamentalSquare | sectionVal p = 0} = {zero}
  positiveDet : 0 < LinearMap.det ((fderiv ℝ localCoefficient zero).toLinearMap)

private theorem northSection_component_smooth (i : Fin 2) :
    ContDiff ℝ ⊤ (fun p => northSection p i) := by
  have h (j : Fin 3) : ContDiff ℝ ⊤ (fun p : Position => (normalizedTexture p.1 p.2 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (normalizedTexture_smooth j)
  fin_cases i <;> simp [northSection, northPauliFrame] <;> fun_prop

private theorem southSection_component_smooth (i : Fin 2) :
    ContDiff ℝ ⊤ (fun p => southSection p i) := by
  have h (j : Fin 3) : ContDiff ℝ ⊤ (fun p : Position => (normalizedTexture p.1 p.2 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (normalizedTexture_smooth j)
  fin_cases i <;> simp [southSection, southPauliFrame] <;> fun_prop

def literalPauliRegularZero : PositiveRegularSectionZero (fun p => projector p.1 p.2) where
  sectionVal := northSection
  localFrame := southSection
  localCoefficient := southFrameCoefficient
  zero := southPreimage
  sectionSmooth := northSection_component_smooth
  sectionPeriodic := northSection_latticePeriodic
  sectionInLine := project_northSection
  frameSmooth := southSection_component_smooth
  frameInLine := project_southSection
  frameValid := by
    have htop : normalizedTexture southPreimage.1 southPreimage.2 2 < 1 := by
      have h := (texture_southPole_unique (by norm_num [southPreimage])
        (by norm_num [southPreimage])).mpr ⟨rfl,rfl⟩
      change normalizedTexture (1/2) (1/2) 2 < 1
      rw [h.2.2]
      norm_num
    have hcont : ContinuousAt (fun p : Position => normalizedTexture p.1 p.2 2) southPreimage :=
      (normalizedTexture_smooth 2).continuous.continuousAt
    have h := hcont.eventually_lt (continuousAt_const (x := southPreimage)) htop
    exact h.mono fun p hp => ⟨southPauliFrame_ne_zero hp, northSection_eq_southSection_smul p hp⟩
  uniqueZero := northSection_zero_set_in_fundamentalSquare
  positiveDet := southFrameCoefficient_determinant_pos

/-- An embedded smooth Hermitian line on the unit two-torus, with a
unitary connection on the trivial rank-two bundle preserving the line. -/
structure PeriodicHermitianLine (P : Position → MagneticMatrix)
    (B : Fin 2 → Position → MagneticMatrix) : Prop where
  projectorSmooth : ∀ i l, ContDiff ℝ ⊤ (fun p => P p i l)
  projectorPeriodic : LatticePeriodic P
  idempotent : ∀ p, P p * P p = P p
  hermitian : ∀ p, (P p).IsHermitian
  lineImage : ∀ p, ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
    (P p).mulVec v = v ↔ ∃ z : ℂ, v = z • w
  connectionSmooth : ∀ j i l, ContDiff ℝ ⊤ (fun p => B j p i l)
  connectionPeriodic : ∀ j, LatticePeriodic (B j)
  skewHermitian : ∀ j p, (B j p)ᴴ = -B j p
  connectionParallel : ∀ j p, (show MagneticMatrix from fun i l => coordinateDerivative j (fun x => P x i l) p) +
    commutator (B j p) (P p) = 0

theorem literalPauliHermitianLine :
    PeriodicHermitianLine (fun p => projector p.1 p.2) magneticConnection where
  projectorSmooth := projector_component_smooth
  projectorPeriodic := projector_latticePeriodic
  idempotent := fun p => projector_idempotent p.1 p.2
  hermitian := fun p => projector_hermitian p.1 p.2
  lineImage := projector_has_line_image
  connectionSmooth := magneticConnection_component_smooth
  connectionPeriodic := magneticConnection_latticePeriodic
  skewHermitian := magneticConnection_skewHermitian
  connectionParallel := magneticConnection_parallel

/-- The holomorphic-section equation with a flat Bloch twist, multiplied
by the constant factor −i. -/
def lineHolomorphicFactor (B : Fin 2 → Position → MagneticMatrix)
    (k : Fin 2 → ℝ) (u : MagneticSection) : MagneticSection :=
  let D (j : Fin 2) (p : Position) := magneticSectionPartial j u p + (B j p).mulVec (u p)
  fun p => (-Complex.I) • (D 0 p + Complex.I • D 1 p) +
    ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) • u p

theorem literal_holomorphicFactor_eq (k : Fin 2 → ℝ) (u : MagneticSection) :
    lineHolomorphicFactor magneticConnection k u =
      magneticBlochFactor 1 (fun j => (k j : ℂ)) u := by
  funext p
  simp only [lineHolomorphicFactor, magneticBlochFactor, covariantCoordinate, one_mul]

/-- The regular-zero formula and the genus-one Riemann–Roch inequality
give a smooth periodic null section at every real phase once expressed
in the common projector-and-connection model. -/
theorem magneticBlochFactor_has_smooth_kernel_of_genusOne
    (degree : (Position → MagneticMatrix) → ℤ)
    (regularZeroFormula : ∀ P B, PeriodicHermitianLine P B →
      Nonempty (PositiveRegularSectionZero P) → degree P = 1)
    (genusOneIndex : ∀ P B, PeriodicHermitianLine P B → 0 < degree P →
      ∀ k : Fin 2 → ℝ, ∃ u : MagneticSection, u ≠ 0 ∧
        (∀ i, ContDiff ℝ ⊤ (fun p => u p i)) ∧ LatticePeriodic u ∧
        (∀ p, (P p).mulVec (u p) = u p) ∧ lineHolomorphicFactor B k u = 0)
    (k : Fin 2 → ℝ) :
    ∃ u : MagneticSection, u ≠ 0 ∧ (∀ i, ContDiff ℝ ⊤ (fun p => u p i)) ∧
      LatticePeriodic u ∧ projectSection u = u ∧
      magneticBlochFactor 1 (fun j => (k j : ℂ)) u = 0 := by
  have hd := regularZeroFormula _ _ literalPauliHermitianLine ⟨literalPauliRegularZero⟩
  obtain ⟨u, hne, hs, hp, hlu, hker⟩ := genusOneIndex _ _ literalPauliHermitianLine
    (by rw [hd]; norm_num) k
  exact ⟨u,hne,hs,hp,funext hlu,(literal_holomorphicFactor_eq k u).symm.trans hker⟩

end PeriodicAcoustic.Remark030
