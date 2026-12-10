import PeriodicAcoustic.Class69ExplicitWeightedReference
import PeriodicAcoustic.Class69LiouvilleSecondWeak
import PeriodicAcoustic.Class69LiouvilleKernelSymmetry

/-! The literal Liouville transverse pencils admit a complete common
weak eigenfamily at each real energy. -/

noncomputable section

open MeasureTheory UnitAddTorus Module.End
open scoped Matrix InnerProductSpace ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

namespace LiouvilleProfiles

variable (p : LiouvilleProfiles)

set_option maxHeartbeats 1000000 in
/-- The first shifted elliptic resolvent produces the genuine compact
eigenblocks. The restriction of the first partial pencil is symmetric
in the same mass coordinates and supplies the second diagonalization. -/
theorem exists_complete_commonWeakEigenfamily (E : ℝ)
    (hm : ∀ y, 0 < p.mass y)
    (hu : ContDiff ℝ ∞ (fun x : ℝ => (p.u x:ℂ)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (p.v x:ℂ)))
    (hw₁ : ContDiff ℝ ∞ (fun x : ℝ => (p.w₁ x:ℂ)))
    (hw₂ : ContDiff ℝ ∞ (fun x : ℝ => (p.w₂ x:ℂ))) :
    ∃ (η : Type) (ψ : η → TransverseFormVector 0) (eig : η → Fin 2 → ℝ),
      (∀ i, p.separated.IsCommonWeakEigenmode 0 E (ψ i) (eig i)) ∧
      Orthonormal ℂ (fun i => transverseMassSqrt p.mass (ψ i).val) ∧
      ∀ f : TransverseL2, (∀ i, transverseWeightedPair p.mass (ψ i).val f = 0) → f = 0 := by
  obtain ⟨D⟩ := exists_weightedTransverseReferenceData p.mass (p.firstPotential E) hm
  let T := D.compactOperator
  let S := transverseMassSqrt p.mass
  let e := transverseMassConjugation p.mass hm
  let X (μ : CompactEigenvalue) := CompactEigenBlock T μ
  let firstEigenvalue (μ : CompactEigenvalue) := μ.val.re⁻¹-D.shift
  let V₀ (μ : CompactEigenvalue) := p.shiftedFirst E (firstEigenvalue μ)
  let V₁ (μ : CompactEigenvalue) := p.shiftedSecond E (firstEigenvalue μ)
  let P (μ : CompactEigenvalue) := separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (V₀ μ))
  let Q (μ : CompactEigenvalue) := separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (V₁ μ))
  have hEig (μ : CompactEigenvalue) (w : X μ) : T w.val = μ.val • w.val :=
    mem_eigenspace_iff.mp w.property
  have hRep (μ : CompactEigenvalue) (w : X μ) (hw : w.val ≠ 0) :
      ∃ u : TransverseFormVector 0,
        S u.val = w.val ∧ IsWeightedTransverseReferenceMode p.mass (p.firstPotential E) u (firstEigenvalue μ) :=
    D.weakMode_of_compactEigen hm μ.val μ.property w.val hw (hEig μ w)
  have hRaw (μ : CompactEigenvalue) (w : X μ) :
      ∃ hd : e.symm w.val ∈ transverseKineticDomain,
        P μ ⟨_,hd⟩+Q μ ⟨_,hd⟩ = 0 := by
    by_cases hw : w.val = 0
    · have hh : e.symm w.val = 0 := by rw [hw,map_zero]
      have hd : e.symm w.val ∈ transverseKineticDomain := hh.symm ▸ transverseKineticDomain.zero_mem
      have hZ : (⟨e.symm w.val,hd⟩ : transverseKineticDomain) = 0 := Subtype.ext hh
      exact ⟨hd,by rw [hZ,map_zero,map_zero,add_zero]⟩
    · obtain ⟨u,hU,hweak⟩ := hRep μ w hw
      have hEq : u.val = e.symm w.val := e.injective (hU.trans (e.apply_symm_apply w.val).symm)
      obtain ⟨hK,hKernel⟩ := p.firstWeakMode_sum_kernel E (firstEigenvalue μ) u hweak
      have hd : e.symm w.val ∈ transverseKineticDomain := hEq ▸ hK
      have hSub : (⟨e.symm w.val,hd⟩ : transverseKineticDomain) = ⟨u.val,hK⟩ := Subtype.ext hEq.symm
      exact ⟨hd,by rw [hSub]; exact hKernel⟩
  let L (μ : CompactEigenvalue) := (e.symm.toLinearMap.comp (X μ).subtype).codRestrict
    transverseKineticDomain (fun w => (hRaw μ w).choose)
  have hL (μ : CompactEigenvalue) (w : X μ) : (L μ w).val = e.symm w.val := rfl
  have hS (μ : CompactEigenvalue) (w : X μ) : S (L μ w).val = w.val := by
    rw [hL]
    exact e.apply_symm_apply w.val
  have hKernel (μ : CompactEigenvalue) (w : X μ) : P μ (L μ w)+Q μ (L μ w) = 0 :=
    (hRaw μ w).choose_spec
  have hPres (μ : CompactEigenvalue) (w : X μ) : S (P μ (L μ w)) ∈ X μ := by
    apply mem_eigenspace_iff.mpr
    change T (S (P μ (L μ w))) = μ.val • S (P μ (L μ w))
    by_cases hw : w.val = 0
    · have hzero : w = 0 := Subtype.ext hw
      simp only [hzero,map_zero,smul_zero]
    have hV₀ (n : TransverseFrequency) : transversePotential (transverseCoordinatePotential 0 (V₀ μ))
        (transverseCoordinatePotential 0 (V₀ μ)).continuous (mFourierBasis n) ∈ transverseKineticDomain :=
      transversePotential_smooth_preservesKineticDomain _
        (transverseCoordinatePotential_smooth 0 (V₀ μ) (p.shiftedFirst_smooth E (firstEigenvalue μ) hu hw₁))
        (transverseKineticMode n)
    have hV₁ (n : TransverseFrequency) : transversePotential (transverseCoordinatePotential 1 (V₁ μ))
        (transverseCoordinatePotential 1 (V₁ μ)).continuous (mFourierBasis n) ∈ transverseKineticDomain :=
      transversePotential_smooth_preservesKineticDomain _
        (transverseCoordinatePotential_smooth 1 (V₁ μ) (p.shiftedSecond_smooth E (firstEigenvalue μ) hv hw₂))
        (transverseKineticMode n)
    obtain ⟨hK,hsol⟩ := separatedTransversePartialPencil_preserves_sum_kernel
      (V₀ μ) (V₁ μ) hV₀ hV₁ (L μ w) (hKernel μ w)
    let g := P μ (L μ w)
    obtain ⟨u,huv⟩ := (transverseFormVector_val_iff_periodicH1 (0:TransversePhase) g).mpr
      (freeTransverseKineticDomain_periodicH1_zero g hK)
    have hD : u.val ∈ transverseKineticDomain := huv.symm ▸ hK
    have hw' : (⟨u.val,hD⟩ : transverseKineticDomain) = ⟨g,hK⟩ := Subtype.ext huv
    have hMode := p.firstWeakMode_of_sum_kernel E (firstEigenvalue μ) u hD (by
      change P μ ⟨u.val,hD⟩+Q μ ⟨u.val,hD⟩ = 0
      rw [hw']
      exact hsol)
    have hC := D.compactEigen_of_weakMode (fun y => (hm y).le) μ.val μ.property
      (D.eigenvalue_real hw (hEig μ w)) u hMode
    simpa only [huv,g] using hC
  let K (μ : CompactEigenvalue) : Module.End ℂ (X μ) :=
    (S.toLinearMap.comp ((P μ).comp (L μ))).codRestrict (X μ) (hPres μ)
  have hKS (μ : CompactEigenvalue) : (K μ).IsSymmetric := by
    intro f g
    change inner ℂ (S (P μ (L μ f))) g.val = inner ℂ f.val (S (P μ (L μ g)))
    rw [← hS μ g,← hS μ f,inner_transverseMassSqrt _ (fun y => (hm y).le),
      inner_transverseMassSqrt _ (fun y => (hm y).le)]
    exact p.partialPencil_weighted_symmetry E (firstEigenvalue μ) hu hv (L μ f) (L μ g) (hKernel μ f) (hKernel μ g)
  have hTS : T.toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp D.compactOperator_selfAdjoint
  obtain ⟨b,ν,hν,hTotal⟩ := exists_complete_compactEigenBlock_basis T D.compactOperator_compact
    hTS (D.compactOperator_injective hm) K hKS
  let η := Σ μ : CompactEigenvalue, Fin (Module.finrank ℂ (X μ))
  have hNV (i : η) : (b i.1 i.2).val ≠ 0 := by
    intro h
    have hz : b i.1 i.2 = 0 := Subtype.ext h
    have hn := (b i.1).orthonormal.norm_eq_one i.2
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  have hModes (i : η) := hRep i.1 (b i.1 i.2) (hNV i)
  choose ψ hψ hψm using hModes
  refine ⟨η,ψ,fun i => ![firstEigenvalue i.1,p.d₀ * firstEigenvalue i.1+ν i.1 i.2],?_,?_,?_⟩
  · intro i
    obtain ⟨hD,hDsum⟩ := p.firstWeakMode_sum_kernel E (firstEigenvalue i.1) (ψ i) (hψm i)
    have hVL : (ψ i).val = (L i.1 (b i.1 i.2)).val := by
      exact e.injective ((hψ i).trans (hS i.1 (b i.1 i.2)).symm)
    have hDom : (⟨(ψ i).val,hD⟩ : transverseKineticDomain) = L i.1 (b i.1 i.2) :=
      Subtype.ext hVL
    have hMult := congrArg (fun v : X i.1 => v.val) (hν i.1 i.2)
    change S (P i.1 (L i.1 (b i.1 i.2))) = (ν i.1 i.2:ℂ) • (b i.1 i.2).val at hMult
    have hPe : P i.1 ⟨(ψ i).val,hD⟩ = (ν i.1 i.2:ℂ) • (ψ i).val := by
      apply e.injective
      change S _ = S _
      rw [hDom,map_smul,hψ]
      exact hMult
    exact p.commonWeakEigenmode_of_partialEigen E (firstEigenvalue i.1) (ν i.1 i.2) (ψ i) hD hu hv hDsum hPe
  · constructor
    · intro i
      change ‖S (ψ i).val‖ = 1
      rw [hψ i]
      exact (b i.1).orthonormal.norm_eq_one i.2
    · rintro ⟨μ,i⟩ ⟨ν,j⟩ hij
      change inner ℂ (S (ψ ⟨μ,i⟩).val) (S (ψ ⟨ν,j⟩).val) = 0
      rw [hψ,hψ]
      by_cases h : μ = ν
      · subst ν
        have hij' : i ≠ j := fun hEq => hij (by cases hEq; rfl)
        exact (b μ).orthonormal.2 hij'
      · have hVal : μ.val ≠ ν.val := fun hEq => h (Subtype.ext hEq)
        exact hTS.orthogonalFamily_eigenspaces hVal (b μ i) (b ν j)
  · apply transverseWeighted_complete_of_massSqrt p.mass hm (fun i => (ψ i).val)
    intro f hf
    apply hTotal f
    intro μ i
    have hh := hf (⟨μ,i⟩ : η)
    change inner ℂ (S (ψ ⟨μ,i⟩).val) f = 0 at hh
    rw [hψ] at hh
    exact hh

end LiouvilleProfiles

end PeriodicAcoustic.Class69

