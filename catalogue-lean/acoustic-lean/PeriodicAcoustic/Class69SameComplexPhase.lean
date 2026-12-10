import PeriodicAcoustic.Class69MassTransportComplex
import PeriodicAcoustic.Class69LiouvilleAllEnergy

/-! Common constant normalization preserves the genuine complex phase,
and the literal Liouville example keeps its fixed source axial phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem fieldEntryCLM_scale (B : Field) (hB : BoundedField B)
    (c : ℝ) (hcB : BoundedField (fun x i j => c*B x i j))
    (i j : Fin 3) (u : CellL2) :
    fieldEntryCLM (fun x i j => c*B x i j) hcB i j u = (c:ℂ) • fieldEntryCLM B hB i j u := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x i j => c*B x i j) hcB i j u,fieldEntryCLM_ae B hB i j u,
    Lp.coeFn_smul (c:ℂ) (fieldEntryCLM B hB i j u)] with x h₁ h₂ h₃
  rw [h₁,h₃]
  change ((c*B x i j:ℝ):ℂ)*u x = (c:ℂ)*fieldEntryCLM B hB i j u x
  rw [h₂,Complex.ofReal_mul,mul_assoc]

private theorem potentialOperator_scale (ρ : Cell → ℝ) (hρ : BoundedPotential ρ)
    (c : ℝ) (hcρ : BoundedPotential (fun x => c*ρ x)) (u : CellL2) :
    potentialOperator (fun x => c*ρ x) hcρ u = (c:ℂ) • potentialOperator ρ hρ u := by
  apply Lp.ext
  filter_upwards [potentialOperator_ae (fun x => c*ρ x) hcρ u,potentialOperator_ae ρ hρ u,
    Lp.coeFn_smul (c:ℂ) (potentialOperator ρ hρ u)] with x h₁ h₂ h₃
  rw [h₁,h₃]
  change ((c*ρ x:ℝ):ℂ)*u x = (c:ℂ)*potentialOperator ρ hρ u x
  rw [h₂,Complex.ofReal_mul,mul_assoc]

theorem complexPencilWithPotential_common_scale
    (B : Field) (hB : BoundedField B) (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (c : ℝ)
    (hBc : BoundedField (fun x i j => c*B x i j)) (hρc : BoundedPotential (fun x => c*ρ x))
    (E : ℝ) (z : Fin 3 → ℂ) :
    complexPencilWithPotential (fun x i j => c*B x i j) hBc 0
      (-(E:ℂ) • potentialOperator (fun x => c*ρ x) hρc) z =
      (c:ℂ) • complexPencilWithPotential B hB 0 (-(E:ℂ) • potentialOperator ρ hρ) z := by
  apply ContinuousLinearMap.ext
  intro u
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  let v := complexPencilWithPotential (fun x i j => c*B x i j) hBc 0
      (-(E:ℂ) • potentialOperator (fun x => c*ρ x) hρc) z u-
      ((c:ℂ) • complexPencilWithPotential B hB 0 (-(E:ℂ) • potentialOperator ρ hρ) z) u
  change inner ℂ v (complexPencilWithPotential (fun x i j => c*B x i j) hBc 0
      (-(E:ℂ) • potentialOperator (fun x => c*ρ x) hρc) z u-
      ((c:ℂ) • complexPencilWithPotential B hB 0 (-(E:ℂ) • potentialOperator ρ hρ) z) u) = 0
  rw [inner_sub_right,smul_apply,inner_smul_right,inner_complexPencilWithPotential,inner_complexPencilWithPotential,
    inner_complexFormPencil,inner_complexFormPencil]
  simp only [Complex.ofReal_zero,zero_mul,sub_zero,smul_apply,fieldEntryCLM_scale B hB c hBc,
    potentialOperator_scale ρ hρ c hρc,inner_smul_right,Finset.mul_sum,mul_add]
  ring

theorem complexPencilWithPotential_common_scale_isUnit
    (B : Field) (hB : BoundedField B) (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (c : ℝ)
    (hBc : BoundedField (fun x i j => c*B x i j)) (hρc : BoundedPotential (fun x => c*ρ x))
    (E : ℝ) (z : Fin 3 → ℂ) (hc : c ≠ 0)
    (h : IsUnit (complexPencilWithPotential B hB 0 (-(E:ℂ) • potentialOperator ρ hρ) z)) :
    IsUnit (complexPencilWithPotential (fun x i j => c*B x i j) hBc 0
      (-(E:ℂ) • potentialOperator (fun x => c*ρ x) hρc) z) := by
  rw [complexPencilWithPotential_common_scale B hB ρ hρ c hBc hρc E z]
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have hC := Complex.ofReal_ne_zero.mpr hc
  have hBij := ContinuousLinearMap.isUnit_iff_bijective.mp h
  constructor
  · intro u v huv
    apply hBij.injective
    apply smul_right_injective _ hC
    exact huv
  · intro v
    obtain ⟨u,hu⟩ := hBij.surjective ((c:ℂ)⁻¹ • v)
    exact ⟨u,by rw [smul_apply,hu,smul_smul,mul_inv_cancel₀ hC,one_smul]⟩

theorem SeparatedFieldData.massTransported_fixedComplex_isUnit {ι : Type*} [Fintype ι]
    (d : SeparatedFieldData ι) (c : ℝ) (hc : c ≠ 0) {T : Phase → Phase}
    (C : MassChartDisplacements (fun x => c*d.density x) T)
    (β : TransversePhase) (E : ℝ)
    (hA : BoundedField (massTransportedField C.forward C.inverse (fun x i j => c*d.field x i j)
      (fun x => c*d.density x)))
    {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (massTransportedField C.forward C.inverse (fun x i j => c*d.field x i j)
      (fun x => c*d.density x)) a)
    (h : IsUnit (d.pencil β sourceAxialPhase E)) :
    IsUnit (complexFormPencil (massTransportedField C.forward C.inverse (fun x i j => c*d.field x i j)
      (fun x => c*d.density x)) hA E (SeparatedFieldData.phase β sourceAxialPhase)) :=
  massTransportedField_complexIsUnit_of_weighted C.forward C.inverse C.smooth_forward C.smooth_inverse C.left C.right
    (fun x i j => c*d.field x i j) (fun x => c*d.density x) C.jacobian_eq hA
    (continuous_boundedField fun i j => continuous_const.mul (d.field_continuous i j))
    (continuous_boundedPotential (continuous_const.mul d.density_continuous)) ha hell _ E
    (complexPencilWithPotential_common_scale_isUnit d.field (continuous_boundedField d.field_continuous)
      d.density (continuous_boundedPotential d.density_continuous) c _ _ E _ hc h)

theorem LiouvilleProfiles.exists_normalized_fixedComplex_isUnit
    (p : LiouvilleProfiles) (h : p.Smooth) (hpos : ∀ x, 0 < p.separated.density x)
    (ha : ∀ x, 0 < p.a x) (hb₁ : ∀ x, 0 < p.b₁ x) (hb₂ : ∀ x, 0 < p.b₂ x)
    (hu : ∀ x, 0 < p.u x) (hv : ∀ x, 0 < p.v x) (huD : ∀ x, p.u x < p.d₀)
    (t₁ t₂ : ℝ) (hChange : p.b₁ t₁/p.b₂ t₁ < p.b₁ t₂/p.b₂ t₂) :
    ∃ (c : ℝ) (hc : 0 < c)
      (hs : ContDiff ℝ ∞ ((fun x => c*p.separated.density x) ∘ torusProjection))
      (hN : (∫ x, c*p.separated.density x) = 1)
      (C : MassChartDisplacements (fun x => c*p.separated.density x)
        (cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (hpos x)) hN).coordinateMap),
      let F : Field := fun x i j => c*p.separated.field x i j
      let A := massTransportedField C.forward C.inverse F (fun x => c*p.separated.density x)
      ∃ hA : BoundedField A, ∀ E : ℝ,
        IsUnit (complexFormPencil A hA E (SeparatedFieldData.phase 0 sourceAxialPhase)) := by
  obtain ⟨c,hc,hs,hN,C,_,⟨a,ha₀,hell⟩,_,_⟩ :=
    p.exists_normalized_massTransport_noFlatOn_markedVariation h hpos ha hb₁ hb₂ hu hv huD t₁ t₂ hChange
  have hEntries := massTransportedField_continuous C.forward C.inverse C.smooth_forward C.smooth_inverse
    (fun x i j => c*p.separated.field x i j)
    (fun i j => continuous_const.mul (p.separated.field_continuous i j))
    (fun x => c*p.separated.density x) (continuous_const.mul p.separated.density_continuous)
    (fun x => mul_pos hc (hpos x))
  let hA := continuous_boundedField hEntries
  refine ⟨c,hc,hs,hN,C,hA,fun E => ?_⟩
  exact p.separated.massTransported_fixedComplex_isUnit c hc.ne' C 0 E hA ha₀ hell
    (p.sourcePencil_allEnergy_isUnit h ha hb₁ hb₂ hu hv huD E)

end PeriodicAcoustic.Class69

