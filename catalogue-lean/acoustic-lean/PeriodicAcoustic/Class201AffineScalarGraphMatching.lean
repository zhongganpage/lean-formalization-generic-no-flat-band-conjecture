import PeriodicAcoustic.Class201AffineScalarResolvent

/-! Normalized physical weak eigenvectors for a mixed affine perturbation
match nearby central eigenspaces in the full form graph. -/

noncomputable section

open Set Filter Module
open scoped Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

open private potentialAffineEigenGraphLift_weak potentialLift_pair_bound
  potentialLift_eventually_norm_op_sub_lt from PeriodicAcoustic.PotentialAffineFibreEigenvectors

def affineScalarEigenGraphLift (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W J : CellL2 →L[ℂ] CellL2) (k : Phase) (p : ℝ × ℝ) : CellL2 →L[ℂ] formGraph k :=
  potentialAffineEigenGraphLift A B hA hB (W+(p.1 : ℂ) • J) k p

theorem continuousAt_affineScalarEigenGraphLift
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W J : CellL2 →L[ℂ] CellL2) (k : Phase) (s E : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B s) a)
    (hW : ComplexCoercive (W+(s : ℂ) • J) b) :
    ContinuousAt (affineScalarEigenGraphLift A B hA hB W J k) (s,E) := by
  let P (z : ℂ) := complexAffineGraphPencilWithPotential A B hA hB (W+z • J) k z
  have hU : IsUnit (P (s : ℂ)) :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs (W+(s : ℂ) • J) k (s : ℂ) ha hb hell hW).1
  have hPa : AnalyticAt ℂ P (s : ℂ) :=
    analyticAt_class201_affineScalarPencil A B hA hB W J k (s : ℂ)
  have hI : AnalyticAt ℂ (fun z => Ring.inverse (P z)) (s : ℂ) :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hU).comp (f := P) hPa
  have hz : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ)) (s,E) :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hrec : ContinuousAt (fun p : ℝ × ℝ => Ring.inverse (P (p.1 : ℂ))) (s,E) :=
    ContinuousAt.comp (g := fun z : ℂ => Ring.inverse (P z)) (f := fun p : ℝ × ℝ => (p.1 : ℂ))
      hI.continuousAt hz
  exact (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).smul
    (continuousAt_const.clm_comp (hrec.clm_comp continuousAt_const))

set_option maxHeartbeats 800000 in
/-- The graph matching used in the local normalized spectral gap implies
the exact weak equations for both the central and nearby mixed pencils. -/
theorem affineScalar_normalized_weak_eigenvectors_graph_close
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) (W J : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (hJs : IsSelfAdjoint J) (hJ : ComplexCoercive J 0)
    (k : Phase) (s E : ℝ) (hs : 0 < s) (hE : 0 < E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hell : RealElliptic (affineField A B s) a) (hsym : ∀ x i j, A x i j = A x j i)
    (hW : ComplexCoercive W b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), ∀ q > 0, RealElliptic (affineField A B p.1) q →
      PresentWithPotential (affineField A B p.1) (W+(p.1 : ℂ) • J) k p.2 → ∃ u v : formGraph k,
      ‖formGraphValue k u‖ = 1 ∧ ‖formGraphValue k v‖ = 1 ∧
      (∀ w : FormVector k, weakForm (affineField A B p.1) w (formGraphEquiv k u) +
        inner ℂ w.val ((W+(p.1 : ℂ) • J) (formGraphValue k u)) = (p.2 : ℂ)*inner ℂ w.val (formGraphValue k u)) ∧
      (∀ w : FormVector k, weakForm (affineField A B s) w (formGraphEquiv k v) +
        inner ℂ w.val ((W+(s : ℂ) • J) (formGraphValue k v)) = (E : ℂ)*inner ℂ w.val (formGraphValue k v)) ∧
      ‖u-v‖ < ε := by
  let T := complexAffineResolventWithAffinePotential A B hA hB W J k
  let G := affineScalarEigenGraphLift A B hA hB W J k
  have he : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  have hW' : ComplexCoercive (W+(s : ℂ) • J) b := affinePotential_coercive W J hJs hJ hW s hs.le
  have hWs' : IsSelfAdjoint (W+(s : ℂ) • J) := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact hWs.isSymmetric.add (hJs.isSymmetric.smul (Complex.conj_ofReal s))
  obtain ⟨hTc,hTs,_,_⟩ := real_properties_complexAffineResolventWithPotential
    A B hA hB hsym hBs (W+(s : ℂ) • J) hWs' k s ha hb hell hW'
  obtain ⟨_,_,_,_,_,_,hclose⟩ := exists_matrix_cluster_with_close_eigenvectors T (s : ℂ) (E : ℂ)⁻¹
    (inv_ne_zero he) (analyticAt_complexAffineResolventWithAffinePotential A B hA hB hBs W J k (s : ℂ)
      ha hb hell hW') hTc hTs
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ)⁻¹)
  have hf : ContinuousAt f (s,E) := (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).prodMk
    ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).inv₀ he)
  let δ := ε / (2*(‖G (s,E)‖+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hg : ContinuousAt G (s,E) := continuousAt_affineScalarEigenGraphLift A B hA hB hBs W J k s E
    ha hb hell hW'
  have hnear := potentialLift_eventually_norm_op_sub_lt G (s,E) hg (ε/2) (half_pos hε)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), 0 < p.2 :=
    continuousAt_snd.tendsto.eventually (lt_mem_nhds hE)
  have hsnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), 0 < p.1 :=
    continuousAt_fst.tendsto.eventually (lt_mem_nhds hs)
  filter_upwards [hf.tendsto.eventually (hclose δ hd),hnear,hpos,hsnear] with p hp hg' hgt hp₀
  intro q hq hell' hpres
  have hWp : ComplexCoercive (W+(p.1 : ℂ) • J) b := affinePotential_coercive W J hJs hJ hW p.1 hp₀.le
  have he' : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt.ne'
  obtain ⟨x₀,hx₀,hn₀⟩ := ((presentWithPotential_iff_complexAffineResolvent_eigenvalue A B hA hB hBs
    (W+(p.1 : ℂ) • J) k p.1 p.2 hq hb hell' hWp he').mp hpres).exists_hasEigenvector
  have hx₀' : T (p.1 : ℂ) x₀ = (p.2 : ℂ)⁻¹ • x₀ := End.mem_eigenspace_iff.mp hx₀
  let x := ((‖x₀‖ : ℂ)⁻¹) • x₀
  have hnx : ‖x‖ = 1 := by simp [x,norm_smul,(norm_pos_iff.mpr hn₀).ne']
  have hx : T (p.1 : ℂ) x = (p.2 : ℂ)⁻¹ • x := by dsimp only [x]; rw [map_smul,hx₀',smul_comm]
  obtain ⟨y,hny,hy,hxy⟩ := hp x hnx hx
  obtain ⟨hu,huw⟩ := potentialAffineEigenGraphLift_weak A B hA hB hBs (W+(p.1 : ℂ) • J) k p hq hb hell' hWp he' x hx
  obtain ⟨hv,hvw⟩ := potentialAffineEigenGraphLift_weak A B hA hB hBs (W+(s : ℂ) • J) k (s,E) ha hb hell hW' he y hy
  refine ⟨G p x,G (s,E) y,(congrArg norm hu).trans hnx,(congrArg norm hv).trans hny,huw,hvw,?_⟩
  apply lt_of_le_of_lt (potentialLift_pair_bound _ _ _ _ hnx)
  have hden : 0 < 2*(‖G (s,E)‖+1) := by positivity
  have hxy' := (lt_div_iff₀ hden).mp hxy
  nlinarith only [hxy',hg',norm_nonneg (x-y)]

end PeriodicAcoustic
