import PeriodicAcoustic.Class39OpticalFamily
import PeriodicAcoustic.Class39OpticalFamilyCriterion
import PeriodicAcoustic.Class39OpticalMultiplier

/-! The Class 39 all-energy theorem in the original coordinates for a
fixed constant transverse conductivity. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 1300000 in
/-- A common positive axial floor and bounds through the fourth axial
derivative suffice. For each fixed transverse mode only the zeroth and
first axial derivatives are required to converge uniformly in the axial
variable. The sequence index is simultaneous over every energy. -/
theorem eventually_noFlatOn_univ_of_uniform_transverse_modes
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (h₀ : ∀ q : TransverseIndex,
      TendstoUniformly (fun i s => opticalTransverseSliceCoeff (α i-axialProfile a₀) s q) 0 l)
    (h₁ : ∀ q : TransverseIndex, TendstoUniformly
      (fun i s => opticalTransverseSliceCoeff (realCoordinateDeriv 0 (α i-axialProfile a₀)) s q) 0 l) :
    ∀ᶠ i in l, NoFlatOn (stationaryField (α i) (fun _ => C) 0) univ := by
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let f := axialOpticalHalfDensity D.ψ J
  let A (i : ι) := axialOpticalTransportedProfile D.ψ J (α i)
  let d (i : ι) := axialOpticalTransportedProfile D.ψ J (α i-axialProfile a₀)
  let W₀ := axialDensityCorrection (fun _ => κ) f
  let U (i : ι) := axialDensityCorrection (d i) f
  obtain ⟨a',ha',B',hB',hκ,_,hW₀s,hFamily,hFourier,hTransfer⟩ :=
    prepare_fixedAxialOptical_family l a₀ ha₀ hper hpos α hα ha hB hFloor hBudget h₀ h₁
      (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym)
  have hAs (i : ι) : SmoothPeriodicScalar (fun x => (A i x : ℂ)) := (hFamily i).1
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) := (hFamily i).2.1
  have hUs (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) := (hFamily i).2.2.1
  have hAx (i : ι) : AxialDerivativesBounded 4 B' (A i) := (hFamily i).2.2.2.2.1
  have hdx (i : ι) : AxialDerivativesBounded 4 B' (d i) := (hFamily i).2.2.2.2.2.1
  have hUx (i : ι) : AxialDerivativesBounded 3 B' (U i) := (hFamily i).2.2.2.2.2.2
  have hFin (n : Index) : Fin.cases (n 0) (fun i : Fin 2 => n i.succ) = n := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have hAll (n : Index) := hFourier (n 0) (fun i : Fin 2 => n i.succ)
  simp only [hFin] at hAll
  let hW₀ : Continuous W₀ := Complex.continuous_re.comp hW₀s.continuous
  let hU (i : ι) : Continuous (U i) := Complex.continuous_re.comp (hUs i).continuous
  let W := axialProfileMultiplier W₀ hW₀
  let Z : CellL2 →L[ℂ] CellL2 := 0
  have hZ : IsSelfAdjoint Z := by simp [Z,IsSelfAdjoint]
  have hZrow (m : ℤ) (v : CellL2) : axialL2Projection m (Z v) = Z (axialL2Projection m v) := by
    simp [Z]
  have homit := eventually_exists_realOmission_of_opticalCoefficients l C hCsym hc₀ hC
    A d U hAs hds hUs ha' hκ hB' hB' hB' hB' hB'
    (fun i x => ((hFamily i).2.2.2.1 x).2) (fun i x => ((hFamily i).2.2.2.1 x).1)
    (fun i => hAx i 0 (by decide))
    (fun i => (hAx i).scalarMomentum_bound (hAs i) (n := 1) (by decide))
    (fun i => (hAx i).scalarMomentum_bound (hAs i) (n := 4) (by decide))
    (fun i => hdx i 0 (by decide))
    (fun i => (hdx i).scalarMomentum_bound (hds i) (n := 4) (by decide))
    (fun i => hUx i 0 (by decide))
    (fun i => (hUx i).scalarMomentum_bound (hUs i) (n := 2) (by decide))
    (fun n => (hAll n).1) (fun n => (hAll n).2)
    W Z (axialProfileMultiplier_isSelfAdjoint W₀ hW₀) hZ hZrow
  filter_upwards [homit] with i hi
  intro E _
  obtain ⟨k,hk⟩ := hi E
  obtain ⟨hV,hVeq⟩ := hTransfer i
  have hPot : potentialOperator (W₀+U i) hV = W+axialProfileMultiplier (U i) (hU i) :=
    (potentialOperator_eq_axialProfileMultiplier (W₀+U i) hV (hW₀.add (hU i))).trans
      (axialProfileMultiplier_add W₀ (U i) hW₀ (hU i) (hW₀.add (hU i)))
  refine ⟨k,fun h => hk ?_⟩
  have hp : PresentWithPotential (stationaryField (A i) (fun _ => C) 0)
      (potentialOperator (W₀+U i) hV) k E := (hVeq k E).mp h
  rw [hPot] at hp
  simpa only [Z,add_zero] using hp

end PeriodicAcoustic.Class39
