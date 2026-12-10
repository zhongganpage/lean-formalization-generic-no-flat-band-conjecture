import PeriodicAcoustic.PotentialAffineResolventCompactness
import PeriodicAcoustic.PotentialFibre
import PeriodicAcoustic.PhysicalAffineCluster

/-! Weak eigenvalues and graph eigenvector lifting for a positive
shifted potential on an affine conductivity path. -/

noncomputable section

open Set Filter Module
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

theorem inner_complexAffineGraphPencilWithPotential_real
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s : ℝ) (v u : formGraph 0) :
    inner ℂ v (complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ) u) =
      weakForm (affineField A B s) (fibreChart k v) (fibreChart k u) +
        inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) := by
  rw [complexAffineGraphPencilWithPotential,complexAffineGraphPencil_real,add_apply,inner_add_right,
    inner_fixedGraphPotential,inner_formPencil_physical,← chart_apply,← chart_apply]
  simp only [Complex.ofReal_zero,zero_mul,sub_zero]

/-- The shifted potential graph inverse, lifted to the physical phase
graph, recovers the weak solution for an ordinary L² source. -/
def potentialAffineGraphSolution (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s : ℂ) : CellL2 →L[ℂ] formGraph k :=
  (formGraphShift 0 k).toContinuousLinearMap.comp
    ((Ring.inverse (complexAffineGraphPencilWithPotential A B hA hB W k s)).comp
      (formGraphValue 0).adjoint)

theorem potentialAffineGraphSolution_value (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s : ℂ) (f : CellL2) :
    formGraphValue k (potentialAffineGraphSolution A B hA hB W k s f) =
      complexAffineResolventWithPotential A B hA hB W k s f := by
  change formGraphValue k (formGraphShift 0 k _) = _
  rw [formGraphValue_shift]
  rfl

theorem potentialAffineGraphSolution_weak (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B s) a)
    (hW : ComplexCoercive W b) (f : CellL2) :
    let u := formGraphEquiv k (potentialAffineGraphSolution A B hA hB W k (s : ℂ) f)
    ∀ v : FormVector k, weakForm (affineField A B s) v u +
      inner ℂ v.val (W u.val) = inner ℂ v.val f := by
  let P := complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ)
  let w := Ring.inverse P ((formGraphValue 0).adjoint f)
  change ∀ v : FormVector k, weakForm (affineField A B s) v (fibreChart k w) +
    inner ℂ v.val (W (fibreChart k w).val) = inner ℂ v.val f
  have hPu : IsUnit P :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs W k (s : ℂ) ha hb hell hW).1
  have hw : P w = (formGraphValue 0).adjoint f :=
    congrArg (fun Q : formGraph 0 →L[ℂ] formGraph 0 => Q ((formGraphValue 0).adjoint f))
      (Ring.mul_inverse_cancel P hPu)
  intro v
  obtain ⟨v,rfl⟩ := (fibreChart k).surjective v
  rw [chart_value,chart_value,← inner_complexAffineGraphPencilWithPotential_real A B hA hB W k s v w]
  rw [show complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ) w =
        (formGraphValue 0).adjoint f from hw,ContinuousLinearMap.adjoint_inner_right]

/-- The reciprocal of a nonzero shifted weak energy is a physical
resolvent eigenvalue, with the same physical eigenvector. -/
theorem presentWithPotential_iff_complexAffineResolvent_eigenvalue
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s E : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B s) a)
    (hW : ComplexCoercive W b) (hE : (E : ℂ) ≠ 0) :
    PresentWithPotential (affineField A B s) W k E ↔ End.HasEigenvalue
      (complexAffineResolventWithPotential A B hA hB W k (s : ℂ)).toLinearMap (E : ℂ)⁻¹ := by
  let R := complexAffineResolventWithPotential A B hA hB W k (s : ℂ)
  let P := complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ)
  let V := formGraphValue 0
  have hPu : IsUnit P :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs W k (s : ℂ) ha hb hell hW).1
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨v,rfl⟩ := (fibreChart k).surjective u
    let f := V v
    have hf : f ≠ 0 := by simpa only [f,chart_value] using hu
    have hp : P v = V.adjoint ((E : ℂ) • f) := by
      apply ext_inner_left ℂ
      intro w
      change inner ℂ w (complexAffineGraphPencilWithPotential A B hA hB W k (s : ℂ) v) =
        inner ℂ w (V.adjoint ((E : ℂ) • f))
      rw [inner_complexAffineGraphPencilWithPotential_real,ContinuousLinearMap.adjoint_inner_right,
        inner_smul_right,← chart_value k v,← chart_value k w]
      exact he (fibreChart k w)
    have hPleft : Ring.inverse P (P v) = v :=
      congrArg (fun Q : formGraph 0 →L[ℂ] formGraph 0 => Q v) (Ring.inverse_mul_cancel P hPu)
    have hR : R ((E : ℂ) • f) = f := by
      change V (Ring.inverse P (V.adjoint ((E : ℂ) • f))) = f
      rw [← hp,hPleft]
    have hR' : (E : ℂ) • R f = f := by simpa only [map_smul] using hR
    have hfR : R f = (E : ℂ)⁻¹ • f := calc
      _ = (E : ℂ)⁻¹ • ((E : ℂ) • R f) := by rw [smul_smul,inv_mul_cancel₀ hE,one_smul]
      _ = _ := congrArg ((E : ℂ)⁻¹ • ·) hR'
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hfR,hf⟩
  · intro h
    obtain ⟨f,hf,hf₀⟩ := h.exists_hasEigenvector
    have hfR : R f = (E : ℂ)⁻¹ • f := End.mem_eigenspace_iff.mp hf
    let u := formGraphEquiv k (potentialAffineGraphSolution A B hA hB W k (s : ℂ) ((E : ℂ) • f))
    have hu : u.val = f := by
      change formGraphValue k (potentialAffineGraphSolution A B hA hB W k (s : ℂ) ((E : ℂ) • f)) = f
      rw [potentialAffineGraphSolution_value]
      change R ((E : ℂ) • f) = f
      rw [map_smul,hfR,smul_inv_smul₀ hE]
    refine ⟨u,hu.symm ▸ hf₀,fun v => ?_⟩
    have hweak := potentialAffineGraphSolution_weak A B hA hB hBs W k s ha hb hell hW ((E : ℂ) • f) v
    change weakForm (affineField A B s) v u + inner ℂ v.val (W u.val) =
      inner ℂ v.val ((E : ℂ) • f) at hweak
    rwa [inner_smul_right,← hu] at hweak

/-- Lift a physical eigenvector with shifted energy E by multiplying the
graph solution by E. -/
def potentialAffineEigenGraphLift (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (p : ℝ × ℝ) : CellL2 →L[ℂ] formGraph k :=
  (p.2 : ℂ) • potentialAffineGraphSolution A B hA hB W k (p.1 : ℂ)

theorem continuousAt_potentialAffineEigenGraphLift
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (s E : ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B s) a)
    (hW : ComplexCoercive W b) :
    ContinuousAt (potentialAffineEigenGraphLift A B hA hB W k) (s,E) := by
  let P := complexAffineGraphPencilWithPotential A B hA hB W k
  have hU : IsUnit (P (s : ℂ)) :=
    (complexAffineGraphPencilWithPotential_inverse_bound A B hA hB hBs W k (s : ℂ) ha hb hell hW).1
  have hPa : AnalyticAt ℂ P (s : ℂ) :=
    (analyticAt_complexAffineGraphPencil A B hA hB 0 k (s : ℂ)).add analyticAt_const
  have hI : AnalyticAt ℂ (fun z => Ring.inverse (P z)) (s : ℂ) :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := formGraph 0 →L[ℂ] formGraph 0)) _ hU).comp (f := P) hPa
  have hz : ContinuousAt (fun p : ℝ × ℝ => (p.1 : ℂ)) (s,E) :=
    Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
  have hrec : ContinuousAt (fun p : ℝ × ℝ => Ring.inverse (P (p.1 : ℂ))) (s,E) :=
    ContinuousAt.comp (g := fun z : ℂ => Ring.inverse (P z)) (f := fun p : ℝ × ℝ => (p.1 : ℂ))
      hI.continuousAt hz
  exact (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).smul
    (continuousAt_const.clm_comp (hrec.clm_comp continuousAt_const))

private theorem potentialAffineEigenGraphLift_weak (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (p : ℝ × ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hell : RealElliptic (affineField A B p.1) a)
    (hW : ComplexCoercive W b) (hE : (p.2 : ℂ) ≠ 0) (f : CellL2)
    (hf : complexAffineResolventWithPotential A B hA hB W k (p.1 : ℂ) f = (p.2 : ℂ)⁻¹ • f) :
    let u := potentialAffineEigenGraphLift A B hA hB W k p f
    formGraphValue k u = f ∧ ∀ v : FormVector k,
      weakForm (affineField A B p.1) v (formGraphEquiv k u) +
        inner ℂ v.val (W (formGraphValue k u)) =
      (p.2 : ℂ) * inner ℂ v.val (formGraphValue k u) := by
  let u := potentialAffineEigenGraphLift A B hA hB W k p f
  have hsol : u = potentialAffineGraphSolution A B hA hB W k (p.1 : ℂ) ((p.2 : ℂ) • f) := by
    simp only [u,potentialAffineEigenGraphLift,smul_apply,map_smul]
  have hu : formGraphValue k u = f := by
    rw [hsol,potentialAffineGraphSolution_value,map_smul,hf,smul_inv_smul₀ hE]
  refine ⟨hu,fun v => ?_⟩
  have hw := potentialAffineGraphSolution_weak A B hA hB hBs W k p.1 ha hb hell hW ((p.2 : ℂ) • f) v
  change weakForm (affineField A B p.1) v
      (formGraphEquiv k (potentialAffineGraphSolution A B hA hB W k (p.1 : ℂ) ((p.2 : ℂ) • f))) +
      inner ℂ v.val (W (formGraphValue k
        (potentialAffineGraphSolution A B hA hB W k (p.1 : ℂ) ((p.2 : ℂ) • f)))) =
      inner ℂ v.val ((p.2 : ℂ) • f) at hw
  rwa [← hsol,inner_smul_right,← hu] at hw

private theorem potentialLift_pair_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (G H : X →L[ℂ] Y) (x y : X) (hx : ‖x‖ = 1) :
    ‖G x - H y‖ ≤ ‖G-H‖ + ‖H‖*‖x-y‖ := by
  calc _ = ‖(G-H) x + H (x-y)‖ := by rw [sub_apply,map_sub]; congr 1; abel
       _ ≤ ‖(G-H) x‖ + ‖H (x-y)‖ := norm_add_le _ _
       _ ≤ _ := by simpa only [hx,mul_one] using add_le_add ((G-H).le_opNorm x) (H.le_opNorm (x-y))

private theorem potentialLift_eventually_norm_op_sub_lt {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [TopologicalSpace Z]
    (G : Z → X →L[ℂ] Y) (z : Z) (hg : ContinuousAt G z) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 z, ‖G p - G z‖ < ε := by
  simpa only [dist_eq_norm] using ((Metric.tendsto_nhds (u := G) (a := G z)).mp hg.tendsto ε hε)

set_option maxHeartbeats 600000 in
/-- Near a positive shifted energy, nearby normalized weak eigenvectors
can be matched in graph norm with normalized central eigenvectors, at
arbitrary multiplicity. -/
theorem potentialAffine_normalized_weak_eigenvectors_graph_close
    (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (k : Phase) (s E : ℝ) (hE : 0 < E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hell : RealElliptic (affineField A B s) a) (hsym : ∀ x i j, A x i j = A x j i)
    (hW : ComplexCoercive W b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), ∀ q > 0, RealElliptic (affineField A B p.1) q →
      PresentWithPotential (affineField A B p.1) W k p.2 → ∃ u v : formGraph k,
      ‖formGraphValue k u‖ = 1 ∧ ‖formGraphValue k v‖ = 1 ∧
      (∀ w : FormVector k, weakForm (affineField A B p.1) w (formGraphEquiv k u) +
        inner ℂ w.val (W (formGraphValue k u)) = (p.2 : ℂ)*inner ℂ w.val (formGraphValue k u)) ∧
      (∀ w : FormVector k, weakForm (affineField A B s) w (formGraphEquiv k v) +
        inner ℂ w.val (W (formGraphValue k v)) = (E : ℂ)*inner ℂ w.val (formGraphValue k v)) ∧
      ‖u-v‖ < ε := by
  let T := complexAffineResolventWithPotential A B hA hB W k
  let G := potentialAffineEigenGraphLift A B hA hB W k
  have he : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE.ne'
  obtain ⟨hTc,hTs,_,_⟩ := real_properties_complexAffineResolventWithPotential
    A B hA hB hsym hBs W hWs k s ha hb hell hW
  obtain ⟨_,_,_,_,_,_,hclose⟩ := exists_matrix_cluster_with_close_eigenvectors T (s : ℂ) (E : ℂ)⁻¹
    (inv_ne_zero he) (analyticAt_complexAffineResolventWithPotential A B hA hB hBs W k (s : ℂ)
      ha hb hell hW) hTc hTs
  let f (p : ℝ × ℝ) : ℂ × ℂ := ((p.1 : ℂ), (p.2 : ℂ)⁻¹)
  have hf : ContinuousAt f (s,E) := (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).prodMk
    ((Complex.continuous_ofReal.continuousAt.comp continuousAt_snd).inv₀ he)
  let δ := ε / (2*(‖G (s,E)‖+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hg : ContinuousAt G (s,E) := continuousAt_potentialAffineEigenGraphLift A B hA hB hBs W k s E
    ha hb hell hW
  have hnear := potentialLift_eventually_norm_op_sub_lt G (s,E) hg (ε/2) (half_pos hε)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,E), 0 < p.2 :=
    continuousAt_snd.tendsto.eventually (lt_mem_nhds hE)
  filter_upwards [hf.tendsto.eventually (hclose δ hd),hnear,hpos] with p hp hg' hgt
  intro q hq hell' hpres
  have he' : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt.ne'
  obtain ⟨x₀,hx₀,hn₀⟩ := ((presentWithPotential_iff_complexAffineResolvent_eigenvalue A B hA hB hBs
    W k p.1 p.2 hq hb hell' hW he').mp hpres).exists_hasEigenvector
  have hx₀' : T (p.1 : ℂ) x₀ = (p.2 : ℂ)⁻¹ • x₀ := End.mem_eigenspace_iff.mp hx₀
  let x := ((‖x₀‖ : ℂ)⁻¹) • x₀
  have hnx : ‖x‖ = 1 := by simp [x,norm_smul,(norm_pos_iff.mpr hn₀).ne']
  have hx : T (p.1 : ℂ) x = (p.2 : ℂ)⁻¹ • x := by dsimp only [x]; rw [map_smul,hx₀',smul_comm]
  obtain ⟨y,hny,hy,hxy⟩ := hp x hnx hx
  obtain ⟨hu,huw⟩ := potentialAffineEigenGraphLift_weak A B hA hB hBs W k p hq hb hell' hW he' x hx
  obtain ⟨hv,hvw⟩ := potentialAffineEigenGraphLift_weak A B hA hB hBs W k (s,E) ha hb hell hW he y hy
  refine ⟨G p x,G (s,E) y,(congrArg norm hu).trans hnx,(congrArg norm hv).trans hny,huw,hvw,?_⟩
  apply lt_of_le_of_lt (potentialLift_pair_bound _ _ _ _ hnx)
  have hden : 0 < 2*(‖G (s,E)‖+1) := by positivity
  have hxy' := (lt_div_iff₀ hden).mp hxy
  nlinarith only [hxy',hg',norm_nonneg (x-y)]

end PeriodicAcoustic
