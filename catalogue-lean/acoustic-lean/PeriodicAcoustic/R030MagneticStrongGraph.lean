import PeriodicAcoustic.R030MagneticEnergyShift
import PeriodicAcoustic.R030MagneticMinusFibre
import PeriodicAcoustic.R030SmoothMagneticProduct

/-! The self-adjoint weighted sandwich realizes the literal cleared
finite-Fourier differential expression on smooth periodic vectors. -/

noncomputable section

open scoped Matrix InnerProductSpace

namespace PeriodicAcoustic.Remark030

open private smoothQ smoothQ_apply from PeriodicAcoustic.R030SmoothMagneticProduct
open private magneticScalarWeightL2 squaredTextureNorm_periodic from PeriodicAcoustic.R030MagneticL2Weights
open private magneticConjugate_apply from PeriodicAcoustic.R030MagneticFibre

theorem squaredTextureWeightSection_smooth (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun p => squaredTextureWeightSection u p i) := by
  have hq : ContDiff ℝ ⊤ smoothQ.val := smoothQ.property
  simpa only [squaredTextureWeightSection, Pi.smul_apply, smul_eq_mul, smoothQ_apply] using
    (hq.pow 2).mul (hu i)

theorem squaredTextureWeightSection_latticePeriodic (u : MagneticSection) (hper : LatticePeriodic u) :
    LatticePeriodic (squaredTextureWeightSection u) := by
  intro p a b
  simp only [squaredTextureWeightSection, hper p a b, squaredTextureNorm_periodic p a b]

theorem magneticWeightL2_smooth_section (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u) :
    magneticWeightL2 (magneticSectionL2 u (fun i => (hu i).continuous) hper) =
    magneticSectionL2 (squaredTextureWeightSection u)
      (fun i => (squaredTextureWeightSection_smooth u hu i).continuous)
      (squaredTextureWeightSection_latticePeriodic u hper) := by
  ext i : 1
  let F := magneticScalarCell (fun p => u p i) (hu i).continuous
    (fun p a b => congrFun (hper p a b) i)
  let G := magneticScalarCell (fun p => squaredTextureWeightSection u p i)
    (squaredTextureWeightSection_smooth u hu i).continuous
    (fun p a b => congrFun (squaredTextureWeightSection_latticePeriodic u hper p a b) i)
  change (magneticScalarMultiplier magneticWeightScalar).mulCLM (magneticScalarToL2 F) =
    magneticScalarToL2 G
  rw [magneticScalarMultiplier_toL2]
  congr 1


def IsLiteralMagneticFibre (k : Fin 2 → ℝ)
    (L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2) : Prop :=
  IsMagneticSandwich k L ∧ ∀ (u : MagneticSection)
    (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (hper : LatticePeriodic u),
    let C := magneticClearedDifferential (fun j => (k j : ℂ)) u
    ∃ (hC : ∀ i, Continuous (fun p => C p i)) (hCper : LatticePeriodic C),
      (magneticFourierEquiv (magneticSectionL2 u (fun i => (hu i).continuous) hper),
       magneticFourierEquiv (magneticSectionL2 C hC hCper)) ∈ L.graph

theorem magneticSandwich_literal {k : Fin 2 → ℝ}
    {L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2}
    (hL : IsMagneticSandwich k L) : IsLiteralMagneticFibre k L := by
  refine ⟨hL,?_⟩
  intro u hu hp
  let kC : Fin 2 → ℂ := fun j => k j
  let V := magneticBlochFactor 1 kC u
  let W := squaredTextureWeightSection V
  let Z := magneticBlochFactor (-1) kC W
  have hV := fun i => magneticBlochFactor_component_smooth 1 kC hu i
  have hVp := magneticBlochFactor_latticePeriodic 1 kC hp
  have hW := fun i => squaredTextureWeightSection_smooth V hV i
  have hWp := squaredTextureWeightSection_latticePeriodic V hVp
  have hZ := fun i => magneticBlochFactor_component_smooth (-1) kC hW i
  have hZp := magneticBlochFactor_latticePeriodic (-1) kC hWp
  have hC : magneticClearedDifferential kC u = Z := magneticClearedDifferential_eq_factorProduct kC u hu
  rw [hC]
  refine ⟨fun i => (hZ i).continuous,hZp,?_⟩
  let X := magneticFourierEquiv (magneticSectionL2 u (fun i => (hu i).continuous) hp)
  let Y := magneticFourierEquiv (magneticSectionL2 V (fun i => (hV i).continuous) hVp)
  let QY := magneticFourierEquiv (magneticSectionL2 W (fun i => (hW i).continuous) hWp)
  let Zl := magneticFourierEquiv (magneticSectionL2 Z (fun i => (hZ i).continuous) hZp)
  have hPlus : (X,Y) ∈ (magneticFibreFactor k).graph := magneticFibreFactor_smooth_graph k u hu hp
  have hMinus : (QY,Zl) ∈ (magneticFibreFactor k).adjoint.graph := by
    rw [← magneticSignedFibreFactor_minus]
    exact magneticSignedFibreFactor_smooth_graph (-1) k W hW hWp
  have hQ : magneticFibreWeight Y = QY := by
    unfold Y QY magneticFibreWeight
    rw [magneticConjugate_apply, magneticWeightL2_smooth_section V hV hVp]
  obtain ⟨v,hv,hdy⟩ := (LinearPMap.mem_graph_iff _).mp hPlus
  have hpair : (magneticFibreWeight ((magneticFibreFactor k) v),Zl) ∈
      (magneticFibreFactor k).adjoint.graph := by
    rw [hdy,hQ]
    exact hMinus
  obtain ⟨a,ha,hy⟩ := (LinearPMap.mem_graph_iff _).mp hpair
  apply (hL X Zl).mpr
  have ha' : a.val = magneticFibreWeight ((magneticFibreFactor k) v) := ha
  have hm : magneticFibreWeight ((magneticFibreFactor k) v) ∈ (magneticFibreFactor k).adjoint.domain := by
    rw [← ha']
    exact a.property
  refine ⟨v,hv,hm,?_⟩
  have hSub : (⟨magneticFibreWeight ((magneticFibreFactor k) v),hm⟩ :
      (magneticFibreFactor k).adjoint.domain) = a := Subtype.ext ha'.symm
  rw [hSub]
  exact hy

theorem magneticFreeChiral_principal_symbol (ξ : Fin 2 → ℝ) :
    ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) * ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) =
      ((ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) : ℂ) := by
  push_cast
  linear_combination -(ξ 1 : ℂ)^2 * Complex.I_mul_I

theorem literal_magnetic_zero_flat_band_of_genusOne
    (degree : (Position → MagneticMatrix) → ℤ)
    (hChern : RegularZeroChernLaw degree) (hIndex : GenusOneIndexLaw degree)
    (k : Fin 2 → ℝ) :
    ∃ L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2, IsSelfAdjoint L ∧
      IsLiteralMagneticFibre k L ∧
      (∀ x y, (x,y) ∈ L.graph → 0 ≤ (inner ℂ x y).re) ∧
      ∃ x : MagneticFourierL2, x ≠ 0 ∧ (x,0) ∈ L.graph := by
  obtain ⟨L,hAdj,hL,hpos,hzero⟩ := magnetic_zero_flat_band_of_genusOne degree hChern hIndex k
  exact ⟨L,hAdj,magneticSandwich_literal hL,hpos,hzero⟩

theorem literal_magnetic_fixed_flat_energy_of_genusOne
    (degree : (Position → MagneticMatrix) → ℤ)
    (hChern : RegularZeroChernLaw degree) (hIndex : GenusOneIndexLaw degree)
    (E : ℝ) (k : Fin 2 → ℝ) :
    ∃ L : MagneticFourierL2 →ₗ.[ℂ] MagneticFourierL2, IsLiteralMagneticFibre k L ∧
      IsSelfAdjoint (realScalarGraphShift L E) ∧ ∃ x : MagneticFourierL2,
        x ≠ 0 ∧ (x,(E : ℂ) • x) ∈ (realScalarGraphShift L E).graph := by
  obtain ⟨L,hL,hAdj,hzero⟩ := magnetic_fixed_flat_energy_of_genusOne degree hChern hIndex E k
  exact ⟨L,magneticSandwich_literal hL,hAdj,hzero⟩

end PeriodicAcoustic.Remark030
