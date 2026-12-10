import PeriodicAcoustic.Class40IrrationalReferenceSigns
import PeriodicAcoustic.Class40IrrationalReferenceSpectral
import PeriodicAcoustic.Class37FullTransversePotential
import PeriodicAcoustic.Class37SchrodingerBadPhaseMeasure
import PeriodicAcoustic.Class38AxialRowForcing
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! The actual zero axial row at pure imaginary linked phase, controlled by
the genuine transverse Schrödinger gap and a bounded negative correction. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class31 Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

theorem fullTransversePotential_isSelfAdjoint (V : TransverseCell → ℝ) (hV : Continuous V) :
    IsSelfAdjoint (fullTransversePotential V hV) :=
  potentialOperator_isSelfAdjoint _ _

private theorem charMul_axialZero (f : CellL2) : charMul (axialSectorCharacter 0) f = f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr,charMul_coeff]
  have hz : axialSectorCharacter 0 = 0 := funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [hz,sub_zero]

private theorem zeroRow_fixed {N : ℕ} (u : finiteBlockGraph N 0) : axialProjection 0 u.1 = u.1 :=
  (finiteReferenceGraphProjection_central (N := N) (r := 0) (by omega) u.1).symm.trans
    (finiteBlockGraph_projection_self N 0 u)

private theorem shiftedTransversePhase_zero (b c : TransversePhase) : shiftedTransversePhase b c 0 = b := by
  funext i
  simp [shiftedTransversePhase]

/-- Omission for the actual transverse Schrödinger operator is exactly the
kernel exclusion needed on the zero graph row at height zero. -/
theorem imaginaryLinkedPencil_zeroRow_kernel_of_transverse_omitted
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (Vy : TransverseCell → ℝ) (hVy : Continuous Vy)
    (α : Cell → ℝ) (hα : Continuous α) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α (fun _ => C) c))
    (hB : BoundedField (stationaryField 0 (fun _ => C) c)) (E e : ℝ) (N : ℕ)
    (homit : ¬ TransverseSchrodingerPresent C Vy hVy b (E+e))
    (u : finiteBlockGraph N 0)
    (hu : ∀ v : finiteBlockGraph N 0,
      inner ℂ v.1 (imaginaryLinkedPencil α (fun _ => C) b c hA (fullTransversePotential Vy hVy) E 0 u.1) =
        (e : ℂ)*inner ℂ (finiteBlockValue N 0 v) (finiteBlockValue N 0 u)) : u = 0 := by
  let k := linkedPhase b c 0
  let u₂ := transverseSectorRestriction b c 0 (fibreChart k u.1)
  have huFix := zeroRow_fixed u
  have hChart : axialFormProjection 0 (fibreChart k u.1) = fibreChart k u.1 := by
    rw [← chart_axialProjection,huFix]
  have huVal : formGraphValue 0 u.1 = transverseL2Lift u₂.val := by
    rw [← chart_value k u.1,← show (transverseFormLift _ u₂).val = transverseL2Lift u₂.val from rfl,
      transverseFormLift_sectorRestriction,shiftedAxialGauge_value,hChart]
    have hz : -axialSectorCharacter 0 = axialSectorCharacter 0 := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hz,charMul_axialZero]
  by_contra hu₀
  have hu₂ : u₂.val ≠ 0 := by
    intro h
    apply hu₀
    apply Subtype.ext
    apply finiteReferenceGraph_eq_of_coeff
    intro n
    rw [huVal,h,transverseL2Lift.map_zero]
    rfl
  apply homit
  rw [← shiftedTransversePhase_zero b c]
  refine ⟨u₂,hu₂,fun v₂ => ?_⟩
  let v := transverseSectorLift b c 0 v₂
  let p := (fibreChart k).symm v
  have hpv : fibreChart k p = v := (fibreChart k).apply_symm_apply v
  have hpFix : axialProjection 0 p = p := by
    apply (fibreChart k).injective
    rw [chart_axialProjection,hpv,axialFormProjection_transverseSectorLift]
  have hp : p ∈ finiteBlockGraph N 0 := (finiteBlockGraph_mem_iff N 0 p).mpr (by
    rw [finiteReferenceGraphProjection_central (N := N) (r := 0) (by omega),hpFix])
  have hvVal : formGraphValue 0 p = transverseL2Lift v₂.val := by
    rw [← chart_value k p,hpv]
    change charMul (axialSectorCharacter 0) (transverseL2Lift v₂.val) = _
    rw [charMul_axialZero]
  have h := hu ⟨p,hp⟩
  rw [imaginaryLinkedPencil_axialRow_pairing α hα (fun _ => C) (fun _ => hCsym) b c hA hB _ E 0 0 p u.1
    hpFix huFix,inner_formPencil_physical] at h
  have htrans : weakForm (stationaryField 0 (fun _ => C) c) (fibreChart k p) (fibreChart k u.1) =
      transverseWeakForm (fun _ => C) v₂ u₂ := by
    rw [hpv,← hChart]
    exact transverseSectorLift_weakForm (fun _ => C) (fun _ _ => continuous_const) b c 0 v₂ (fibreChart k u.1)
  change weakForm (stationaryField 0 (fun _ => C) c) (fibreChart k p) (fibreChart k u.1) -
      (E : ℂ)*inner ℂ (formGraphValue 0 p) (formGraphValue 0 u.1) +
      ((axialLabelMomentum 0 : ℂ)+(0 : ℝ) * Complex.I)^2 *
        inner ℂ (formGraphValue 0 p) (axialProfileMultiplier α hα (formGraphValue 0 u.1)) +
      inner ℂ (formGraphValue 0 p) (fullTransversePotential Vy hVy (formGraphValue 0 u.1)) =
        (e : ℂ)*inner ℂ (formGraphValue 0 p) (formGraphValue 0 u.1) at h
  rw [htrans,hvVal,huVal,fullTransversePotential_apply_lift] at h
  simp only [axialLabelMomentum,Int.cast_zero,mul_zero,Complex.ofReal_zero,zero_add,
    transverseL2Lift.inner_map_map] at h
  rw [Complex.ofReal_add]
  linear_combination h

set_option maxHeartbeats 700000 in
/-- The real zero-row reference has the exact reciprocal spectral radius
bound, with no loss depending on the axial cutoff or transverse phase. -/
theorem exists_imaginaryLinkedPencil_zeroRow_baseline
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (Vy : TransverseCell → ℝ) (hVy : Continuous Vy)
    (α : Cell → ℝ) (hα : Continuous α) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α (fun _ => C) c))
    (hB : BoundedField (stationaryField 0 (fun _ => C) c)) (E : ℝ) (N : ℕ)
    {d : ℝ} (hd : 0 < d) (hell : RealElliptic (stationaryField α (fun _ => C) c) d)
    {g : ℝ} (hg : 0 < g)
    (homit : ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseSchrodingerPresent C Vy hVy b F) :
    let T := imaginaryLinkedPencil α (fun _ => C) b c hA (fullTransversePotential Vy hVy) E 0
    ∃ S : CellL2 →L[ℂ] finiteBlockGraph N 0,
      IsFiniteBlockWeakInverse N 0 T S ∧ ‖(finiteBlockValue N 0).comp S‖ ≤ g⁻¹ ∧
      ∀ f (u : finiteBlockGraph N 0),
        (∀ v : finiteBlockGraph N 0, inner ℂ v.1 (T u.1) = inner ℂ (finiteBlockValue N 0 v) f) →
        u = S f := by
  dsimp only
  let G : TransverseCell → Fin 2 → Fin 2 → ℝ := fun _ => C
  let A := stationaryField α G c
  let V := fullTransversePotential Vy hVy
  let T := imaginaryLinkedPencil α G b c hA V E 0
  let W := finiteBlockValue N 0
  let P := finiteBlockCompression N 0 T
  have hAc := stationaryField_continuous α G c hα (fun _ _ => continuous_const)
  have hAs := stationaryField_symmetric α G c (fun _ => hCsym)
  have hVs := fullTransversePotential_isSelfAdjoint Vy hVy
  have hP (v u : finiteBlockGraph N 0) : inner ℂ v (P u) = inner ℂ v.1 (T u.1) :=
    finiteBlockCompression_inner N 0 T v u
  have hPs (u v : finiteBlockGraph N 0) : inner ℂ (P u) v = inner ℂ u (P v) := by
    have h := complexPencilWithPotential_conjugate_pairing A hA hAs V hVs E (imaginaryLinkedPhase b c 0) v.1 u.1
    rw [imaginaryLinkedPhase_conj,neg_zero] at h
    change inner ℂ v.1 (T u.1) = conj (inner ℂ u.1 (T v.1)) at h
    calc
      _ = conj (inner ℂ v (P u)) := (inner_conj_symm (𝕜 := ℂ) (P u) v).symm
      _ = _ := by rw [hP v u,h,Complex.conj_conj,hP u v]
  have hComp : IsCompactOperator W := isCompactOperator_formGraphValue.comp_clm (finiteBlockGraph N 0).subtypeL
  obtain ⟨d₀,hd₀,B,_,hRe⟩ := physicalGarding_withPotential A hA hAc hAs hd hell V E (imaginaryLinkedPhase b c 0)
  obtain ⟨S,hS,hNorm,hUnique⟩ := @exists_weakInverse_of_symmetric_shift_gap (finiteBlockGraph N 0) CellL2
    inferInstance (Submodule.innerProductSpace _) inferInstance inferInstance inferInstance inferInstance
    P W hPs hComp d₀ B g hd₀ hg
    (fun u => by rw [hP,finiteBlockValue_apply]; exact hRe u.1)
    (fun t ht u hu => imaginaryLinkedPencil_zeroRow_kernel_of_transverse_omitted C hCsym Vy hVy α hα b c hA hB E t N
      (homit (E+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩) u (fun v => (hP v u).symm.trans (hu v)))
  exact ⟨S,fun f v => (hP v (S f)).symm.trans (hS f v),hNorm,
    fun f u hu => hUnique f u (fun v => (hP v u).trans (hu v))⟩

/-- Select a positive closed-window radius and a positive linked height
whose zero-row perturbation is at most half the radius. The same radius
omits the actual transverse spectrum outside a phase set of the stated
measure, at every energy. -/
theorem exists_zeroRow_height_and_badPhase_bound
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a : ℝ} (ha : 0 < a) (hC : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (Vy : TransverseCell → ℝ) (hVy : Continuous Vy) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ g > 0, ∃ τ > 0, τ^2*B ≤ g/2 ∧ ∀ E, volume (schrodingerBadPhases C Vy hVy E g) < ENNReal.ofReal ε := by
  obtain ⟨g,hg,hVol⟩ := exists_uniform_schrodingerBadPhases_measure_lt C hCsym ha hC Vy hVy hε
  let τ := Real.sqrt (g/(2*(B+1)))
  have ht : 0 < g/(2*(B+1)) := div_pos hg (by positivity)
  refine ⟨g,hg,τ,Real.sqrt_pos.mpr ht,?_,fun E => hVol E g ⟨hg.le,le_rfl⟩⟩
  dsimp only [τ]
  rw [Real.sq_sqrt ht.le,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 2*(B+1))).mpr (by nlinarith only [hg])

theorem zeroRow_omit_of_notMem_badPhase
    (C : Matrix (Fin 2) (Fin 2) ℝ) (Vy : TransverseCell → ℝ) (hVy : Continuous Vy)
    (E g : ℝ) {b : TransversePhase} (hb : b ∈ transversePhaseBox (2*Real.pi))
    (hgood : b ∉ schrodingerBadPhases C Vy hVy E g) :
    ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseSchrodingerPresent C Vy hVy b F :=
  fun F hF h => hgood ⟨hb,F,hF,h⟩

end PeriodicAcoustic.Class40
