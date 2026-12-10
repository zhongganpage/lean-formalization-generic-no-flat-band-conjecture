import PeriodicAcoustic.Class69LiteralMassTransport

/-! Common scaling normalizes positive weighted mass while preserving all
physical weak fibres at the same energy. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem weakForm_scale_field (B : Field) (c : ℝ) {k : Phase} (v u : FormVector k) :
    weakForm (fun x i j => c*B x i j) v u = (c:ℂ)*weakForm B v u := by
  unfold weakForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [pairing,Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

private theorem inner_scaledDensity (ρ : Cell → ℝ) (hρ : Continuous ρ) (c : ℝ)
    (v u : CellL2) : inner ℂ v (potentialOperator (fun x => c*ρ x)
      (continuous_boundedPotential (continuous_const.mul hρ)) u) =
      (c:ℂ)*inner ℂ v (potentialOperator ρ (continuous_boundedPotential hρ) u) := by
  rw [inner_potentialOperator,inner_potentialOperator,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.ofReal_mul,mul_assoc,← smul_eq_mul (c:ℂ),inner_smul_right]

theorem presentWithPotential_scaledDensity_iff (B : Field) (ρ : Cell → ℝ) (hρ : Continuous ρ)
    (c : ℝ) (hc : c ≠ 0) (E : ℝ) (k : Phase) :
    PresentWithPotential (fun x i j => c*B x i j)
      (-(E:ℂ) • potentialOperator (fun x => c*ρ x)
        (continuous_boundedPotential (continuous_const.mul hρ))) k 0 ↔
      PresentWithPotential B (-(E:ℂ) • potentialOperator ρ (continuous_boundedPotential hρ)) k 0 := by
  have hscale (v u : FormVector k) :
      weakForm (fun x i j => c*B x i j) v u +
        inner ℂ v.val ((-(E:ℂ) • potentialOperator (fun x => c*ρ x)
          (continuous_boundedPotential (continuous_const.mul hρ))) u.val) =
        (c:ℂ)*(weakForm B v u +
          inner ℂ v.val ((-(E:ℂ) • potentialOperator ρ (continuous_boundedPotential hρ)) u.val)) := by
    simp only [weakForm_scale_field,smul_apply,inner_smul_right]
    rw [inner_scaledDensity ρ hρ c v.val u.val]
    ring
  have hc' : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  simp only [PresentWithPotential,Complex.ofReal_zero,zero_mul,hscale,mul_eq_zero,hc',false_or]

namespace SeparatedFieldData

variable {ι η : Type*} [Fintype ι] [Nonempty ι] (d : SeparatedFieldData ι)

/-- The source's normalization is derived from positive density. The
physical output is the pushforward of the commonly rescaled pair. -/
theorem exists_normalized_triangularMassTransport_noFlatOn
    (hρ : ContDiff ℝ ∞ (d.density ∘ torusProjection))
    (hpos : ∀ x, 0 < d.density x)
    (β : TransversePhase) (hm : ∀ y, 0 < d.transverseMass y)
    (ha : ∀ t, 0 < d.axialConductivity t) (hb : ∀ j t, 0 < d.transverseTime j t)
    (hC : ∀ j y (v : Fin 2 → ℝ), v ≠ 0 →
      0 < ∑ i, ∑ l, d.transverseTensor j i l y*(v i*v l))
    (ψ : ℝ → η → TransverseFormVector β) (eig : ℝ → η → ι → ℝ)
    (heig : ∀ E i, d.IsCommonWeakEigenmode β E (ψ E i) (eig E i))
    (hComplete : ∀ E (f : TransverseL2),
      (∀ i, transverseWeightedPair d.transverseMass (ψ E i).val f = 0) → f = 0) :
    ∃ (c : ℝ) (hc : 0 < c)
      (hs : ContDiff ℝ ∞ ((fun x => c*d.density x) ∘ torusProjection))
      (hN : (∫ x, c*d.density x) = 1)
      (C : MassChartDisplacements (fun x => c*d.density x)
        (cellTriangularMassChart (fun x => c*d.density x) hs
          (fun x => mul_pos hc (hpos x)) hN).coordinateMap),
      NoFlatOn (massTransportedField C.forward C.inverse (fun x i j => c*d.field x i j)
        (fun x => c*d.density x)) univ := by
  let M := ∫ x, d.density x
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    d.density_continuous.continuousOn
  have hM : 0 < M := (hpos x).trans_le (by
    calc
      d.density x = ∫ _ : Cell, d.density x := by simp
      _ ≤ M := integral_mono (integrable_const _)
        (d.density_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun y => hx (mem_univ y)))
  let c := M⁻¹
  have hc : 0 < c := inv_pos.mpr hM
  have hs : ContDiff ℝ ∞ ((fun x => c*d.density x) ∘ torusProjection) := contDiff_const.mul hρ
  have hN : (∫ x, c*d.density x) = 1 := by
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  obtain ⟨C⟩ := cellTriangularMassChart_exists_displacements (fun x => c*d.density x) hs
    (fun x => mul_pos hc (hpos x)) hN
  obtain ⟨a,ha₀,hell⟩ := d.source_elliptic hm ha hb hC
  refine ⟨c,hc,hs,hN,C,?_⟩
  intro E _
  obtain ⟨k,hk⟩ := d.exists_weighted_real_omission β E ha ha₀ hell
    (ψ E) (eig E) (heig E) (hComplete E)
  refine ⟨k,fun hp => hk ((presentWithPotential_scaledDensity_iff d.field d.density d.density_continuous
    c hc.ne' E k).mp ?_)⟩
  exact (massTransportedField_present_iff_weighted C.forward C.inverse C.smooth_forward
    C.smooth_inverse C.left C.right (fun x i j => c*d.field x i j) (fun x => c*d.density x)
    (continuous_boundedPotential (continuous_const.mul d.density_continuous)) C.jacobian_eq E k).mp hp

end SeparatedFieldData

end PeriodicAcoustic.Class69

