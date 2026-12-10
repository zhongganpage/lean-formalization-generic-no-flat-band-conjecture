import PeriodicAcoustic.Class69LiouvilleCommonBasis
import PeriodicAcoustic.Class69MassTransportSmooth
import PeriodicAcoustic.Class69LiouvilleSourceSmooth

/-! The literal Liouville family has all-energy weighted exclusion and
its normalized physical acoustic tensor has distinct marked slices. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped Matrix ContDiff BigOperators

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace LiouvilleProfiles

variable (p : LiouvilleProfiles)

private theorem complex_profile_smooth (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp h

theorem sourcePencil_allEnergy_isUnit (h : p.Smooth)
    (ha : ∀ x, 0 < p.a x) (hb₁ : ∀ x, 0 < p.b₁ x) (hb₂ : ∀ x, 0 < p.b₂ x)
    (hu : ∀ x, 0 < p.u x) (hv : ∀ x, 0 < p.v x) (huD : ∀ x, p.u x < p.d₀) :
    ∀ E : ℝ, IsUnit (p.separated.pencil 0 sourceAxialPhase E) := by
  have hm := p.mass_positive hu hv
  obtain ⟨a,ha₀,hell⟩ := p.separated.source_elliptic hm ha
    (p.transverseTime_positive hb₁ hb₂) (p.transverseTensor_positive hu hv huD)
  intro E
  obtain ⟨η,ψ,eig,heig,_,hComplete⟩ := p.exists_complete_commonWeakEigenfamily E hm
    (complex_profile_smooth _ h.u) (complex_profile_smooth _ h.v)
    (complex_profile_smooth _ h.w₁) (complex_profile_smooth _ h.w₂)
  exact p.separated.sourcePencil_isUnit 0 E ha ha₀ hell ψ eig heig hComplete

private theorem scale_principalField (c : ℝ) :
    (fun x i j => c*p.separated.field x i j) =
      liouvillePrincipalField (c • p.a : C(UnitAddCircle,ℝ)) (c • p.b₁ : C(UnitAddCircle,ℝ))
        (c • p.b₂ : C(UnitAddCircle,ℝ)) p.u p.v p.d₀ := by
  rw [p.separated_field_eq]
  funext x i j
  by_cases hij : i = j
  · subst j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;>
      simp [liouvillePrincipalField,smul_eq_mul] <;> ring
  · simp [liouvillePrincipalField,hij]

/-- The literal normalized physical tensor has no flat energy, is
uniformly elliptic, and its two actual planar slices have different
marked conformal classes. -/
theorem exists_normalized_massTransport_noFlatOn_markedVariation
    (h : p.Smooth) (hpos : ∀ x, 0 < p.separated.density x)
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
      NoFlatOn A univ ∧ (∃ a, 0 < a ∧ RealElliptic A a) ∧
      (∀ i j, ContDiff ℝ ∞ ((fun x => A x i j) ∘ torusProjection)) ∧
      ¬ ∃ G : TransversePhase → TransversePhase, MarkedPlaneMetricMap G
        ((cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (hpos x)) hN).physicalSliceMetric C F t₁)
        ((cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (hpos x)) hN).physicalSliceMetric C F t₂) := by
  let d := p.separated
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
  have hc := inv_pos.mpr hM
  let ρ (x : Cell) := c*d.density x
  have hρ : ContDiff ℝ ∞ (ρ ∘ torusProjection) := contDiff_const.mul (p.density_smooth h)
  have hρp (x : Cell) : 0 < ρ x := mul_pos hc (hpos x)
  have hN : (∫ x, ρ x) = 1 := by
    rw [show ρ = fun x => c*d.density x from rfl,integral_const_mul]
    exact inv_mul_cancel₀ hM.ne'
  obtain ⟨C⟩ := cellTriangularMassChart_exists_displacements ρ hρ hρp hN
  let F : Field := fun x i j => c*d.field x i j
  let A := massTransportedField C.forward C.inverse F ρ
  have hm := p.mass_positive hu hv
  obtain ⟨a,ha₀,hell⟩ := d.source_elliptic hm ha
    (p.transverseTime_positive hb₁ hb₂) (p.transverseTensor_positive hu hv huD)
  have hρc : Continuous ρ := continuous_const.mul d.density_continuous
  have hFc (i j : Fin 3) : Continuous (fun x => F x i j) := continuous_const.mul (d.field_continuous i j)
  have hFE : RealElliptic F (c*a) := by
    intro x v
    have hh := mul_le_mul_of_nonneg_left (hell x v) hc.le
    simpa only [F,Finset.mul_sum,mul_assoc] using hh
  have hAE := massTransportedField_elliptic C.forward C.inverse C.smooth_forward C.smooth_inverse
    C.right F hFc (c*a) (mul_pos hc ha₀) hFE ρ hρc hρp
  have hFS (i j : Fin 3) : ContDiff ℝ ∞ ((fun x => F x i j) ∘ torusProjection) :=
    contDiff_const.mul (p.principalField_smooth h i j)
  refine ⟨c,hc,hρ,hN,C,?_,hAE,
    massTransportedField_smooth C.forward C.inverse C.smooth_forward C.smooth_inverse F hFS ρ hρ hρp,?_⟩
  · intro E _
    obtain ⟨η,ψ,eig,heig,_,hComplete⟩ := p.exists_complete_commonWeakEigenfamily E hm
      (complex_profile_smooth _ h.u) (complex_profile_smooth _ h.v)
      (complex_profile_smooth _ h.w₁) (complex_profile_smooth _ h.w₂)
    obtain ⟨k,hk⟩ := d.exists_weighted_real_omission 0 E ha ha₀ hell ψ eig heig hComplete
    refine ⟨k,fun hp => hk ((presentWithPotential_scaledDensity_iff d.field d.density d.density_continuous
      c hc.ne' E k).mp ?_)⟩
    exact (massTransportedField_present_iff_weighted C.forward C.inverse C.smooth_forward
      C.smooth_inverse C.left C.right F ρ (continuous_boundedPotential hρc) C.jacobian_eq E k).mp hp
  · let a' : C(UnitAddCircle,ℝ) := c • p.a
    let b₁' : C(UnitAddCircle,ℝ) := c • p.b₁
    let b₂' : C(UnitAddCircle,ℝ) := c • p.b₂
    have hRatio (t : ℝ) : b₁' t/b₂' t = p.b₁ t/p.b₂ t := by
      change (c*p.b₁ t)/(c*p.b₂ t) = _
      rw [mul_div_mul_left _ _ hc.ne']
    have hNew : b₁' t₁/b₂' t₁ < b₁' t₂/b₂' t₂ := by rwa [hRatio,hRatio]
    rw [p.scale_principalField c]
    exact liouvillePrincipalField_no_marked_conformal_map_transported _ C hρp
      a' b₁' b₂' p.u p.v p.d₀ (fun t => mul_pos hc (ha t)) (fun t => mul_pos hc (hb₁ t))
      (fun t => mul_pos hc (hb₂ t)) hu hv huD h.u h.v t₁ t₂ hNew

end LiouvilleProfiles

end PeriodicAcoustic.Class69

