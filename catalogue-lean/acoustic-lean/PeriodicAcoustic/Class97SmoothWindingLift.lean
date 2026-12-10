import PeriodicAcoustic.Class97CoverWinding
import PeriodicAcoustic.Class97GraphLift

/-! Smoothness of the real periodic phase follows locally by rotating the
nonzero complex field into the domain of the principal logarithm. -/

noncomputable section

open Set Filter Topology UnitAddTorus
open scoped ComplexConjugate ContDiff unitInterval

namespace PeriodicAcoustic.Class97

private def phaseHomeomorphism : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := 1) one_ne_zero

private def unitPart (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z/(‖z‖ : ℂ),mem_sphere_zero_iff_norm.2 (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)])⟩

/-- The ordinary winding phase of a nonzero complex scalar, with its
modulus removed and one turn identified with one unit of AddCircle. -/
def nonzeroPhase (z : ℂ) (hz : z ≠ 0) : UnitAddCircle :=
  phaseHomeomorphism.symm (unitPart z hz)

theorem nonzeroPhase_eq_argument (z : ℂ) (hz : z ≠ 0) :
    nonzeroPhase z hz = ((z.arg/(2*Real.pi) : ℝ) : UnitAddCircle) := by
  apply phaseHomeomorphism.injective
  change phaseHomeomorphism (phaseHomeomorphism.symm (unitPart z hz)) =
    phaseHomeomorphism (↑(z.arg/(2*Real.pi) : ℝ))
  rw [Homeomorph.apply_symm_apply]
  unfold phaseHomeomorphism
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  apply Subtype.ext
  simp only [unitPart,Circle.coe_exp,div_one]
  have hπ : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [show 2*Real.pi*(z.arg/(2*Real.pi)) = z.arg by field_simp]
  have e := Complex.norm_mul_exp_arg_mul_I z
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).2 (by
    rw [mul_comm]
    exact e.symm)

private theorem nonzeroPhase_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    nonzeroPhase (z*w) (mul_ne_zero hz hw) = nonzeroPhase z hz + nonzeroPhase w hw := by
  apply phaseHomeomorphism.injective
  change phaseHomeomorphism (phaseHomeomorphism.symm (unitPart (z*w) (mul_ne_zero hz hw))) =
    phaseHomeomorphism (nonzeroPhase z hz + nonzeroPhase w hw)
  rw [Homeomorph.apply_symm_apply]
  have hMap (u v : UnitAddCircle) :
      phaseHomeomorphism (u+v) = phaseHomeomorphism u * phaseHomeomorphism v := by
    simp [phaseHomeomorphism,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  rw [hMap]
  simp only [nonzeroPhase,Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change (z*w)/(‖z*w‖ : ℂ) = (z/(‖z‖ : ℂ))*(w/(‖w‖ : ℂ))
  rw [norm_mul,Complex.ofReal_mul,div_mul_div_comm]

private theorem nonzeroPhase_continuous (P : Cell → ℂ) (hP : Continuous P) (hnz : ∀ x, P x ≠ 0) :
    Continuous (fun x => nonzeroPhase (P x) (hnz x)) := by
  apply phaseHomeomorphism.symm.continuous.comp
  exact (hP.div (Complex.continuous_ofReal.comp hP.norm) (fun x =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hnz x)))).subtype_mk _

private theorem coverLift_transverse {f : Cell → UnitAddCircle} (hTf : TransverseFunction f)
    {g : Cell → ℝ} (hg : Continuous g) (he : ∀ x, (g x : UnitAddCircle) = f x) :
    TransverseFunction g := by
  intro x y hxy
  let G (s : UnitAddCircle) := g (Function.update x 0 s)
  have hG : Continuous G := by
    apply hg.comp
    apply continuous_pi
    intro j
    by_cases hj : j = 0
    · subst j
      change Continuous (fun s : UnitAddCircle => Function.update x 0 s 0)
      rw [show (fun s : UnitAddCircle => Function.update x 0 s 0) = id by
        funext s
        simp]
      exact continuous_id
    · simpa only [Function.update_of_ne hj] using
        (continuous_const : Continuous (fun _ : UnitAddCircle => x j))
  have hC (s t : UnitAddCircle) : (G s : UnitAddCircle) = (G t : UnitAddCircle) := by
    rw [he,he]
    apply hTf
    intro j hj
    simp [Function.update_of_ne hj]
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hG hC (x 0) (y 0)
  have hx : Function.update x 0 (x 0) = x := by simp
  have hy : Function.update x 0 (y 0) = y := by
    ext j
    by_cases hj : j = 0
    · subst j
      simp
    · simp only [Function.update_of_ne hj,hxy j hj]
  simpa only [G,hx,hy] using h

private theorem nonzeroPhase_lift_smooth {P : Cell → ℂ} (hP : SmoothPeriodicScalar P)
    (hnz : ∀ x, P x ≠ 0) {g : Cell → ℝ} (hg : Continuous g)
    (he : ∀ x, (g x : UnitAddCircle) = nonzeroPhase (P x) (hnz x)) :
    ContDiff ℝ ∞ (g ∘ torusProjection) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  let G := g ∘ torusProjection
  let Q := P ∘ torusProjection
  let S (x : Phase) := Q x/Q y
  have hS : S y = 1 := div_self (hnz _)
  have hSnz (x : Phase) : S x ≠ 0 := div_ne_zero (hnz _) (hnz _)
  have hSC : ContDiffAt ℝ ∞ S y := hP.contDiffAt.div_const _
  have hSlit : S y ∈ Complex.slitPlane := by
    rw [hS]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
  let K (x : Phase) := G y + (S x).arg/(2*Real.pi)
  have hlog := (Complex.contDiffAt_log (n := ∞) hSlit).restrict_scalars ℝ
  have hArg : ContDiffAt ℝ ∞ (fun x => (S x).arg) y := by
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using
      Complex.imCLM.contDiff.contDiffAt.comp y (hlog.comp y hSC)
  have hK : ContDiffAt ℝ ∞ K y := contDiffAt_const.add (hArg.div_const _)
  have hKy : K y = G y := by simp [K,hS]
  have hG : Continuous G := hg.comp torusProjection_quotient.continuous
  have hcover (x : Phase) : (G x : UnitAddCircle) = (K x : UnitAddCircle) := by
    change (g (torusProjection x) : UnitAddCircle) = _
    rw [he]
    change nonzeroPhase (Q x) (hnz _) =
      (↑(G y + (S x).arg/(2*Real.pi) : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add,← nonzeroPhase_eq_argument (S x) (hSnz x)]
    have hGy : (G y : UnitAddCircle) = nonzeroPhase (Q y) (hnz _) := he _
    rw [hGy,add_comm,← nonzeroPhase_mul (S x) (Q y) (hSnz x) (hnz _)]
    have hprod : S x*Q y = Q x := div_mul_cancel₀ _ (hnz _)
    unfold nonzeroPhase
    apply congrArg phaseHomeomorphism.symm
    apply Subtype.ext
    change (Q x)/(‖Q x‖ : ℂ) = (S x*Q y)/(‖S x*Q y‖ : ℂ)
    rw [hprod]
  obtain ⟨U,hU,hUy,hInj⟩ := (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).isLocallyInjective (G y)
  have h1 : ∀ᶠ x in 𝓝 y, G x ∈ U := hG.continuousAt (hU.mem_nhds hUy)
  have h2 : ∀ᶠ x in 𝓝 y, K x ∈ U := hK.continuousAt (hU.mem_nhds (hKy ▸ hUy))
  have hE : G =ᶠ[𝓝 y] K := by
    filter_upwards [h1,h2] with x hx hx'
    exact hInj hx hx' (hcover x)
  exact hK.congr_of_eventuallyEq hE

/-- The Class 97 zero-winding assumption produces a genuinely smooth
periodic transverse half-height with the exact conjugate phase ratio. -/
theorem exists_smooth_zeroWinding_graphHalf
    (P : Cell → ℂ) (hP : SmoothPeriodicScalar P) (hnz : ∀ x, P x ≠ 0)
    (hT : TransverseFunction P) (hW : CoordinateZeroWinding (fun x => nonzeroPhase (P x) (hnz x))) :
    ∃ ψ : Cell → ℝ, TransverseFunction ψ ∧
      SmoothPeriodicScalar (fun x => ((2*ψ x : ℝ) : ℂ)) ∧
      ∀ x, fourier 1 ((2*ψ x : ℝ) : UnitAddCircle) = conj (P x)/P x := by
  have hTf : TransverseFunction (fun x => nonzeroPhase (P x) (hnz x)) := by
    intro x y hxy
    simp only [nonzeroPhase_eq_argument,hT x y hxy]
  obtain ⟨g,hg,he⟩ := exists_continuous_periodic_coverLift _
    (nonzeroPhase_continuous P hP.continuous hnz) hW
  have hTg := coverLift_transverse hTf hg he
  have hs := nonzeroPhase_lift_smooth hP hnz hg he
  refine ⟨fun x => -g x,fun x y hxy => congrArg Neg.neg (hTg x y hxy),?_,?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hs.neg)
  · intro x
    have hθ := he x
    rw [nonzeroPhase_eq_argument] at hθ
    have hg' : (↑(2*(-g x) : ℝ) : UnitAddCircle) = ↑(2*argumentHalfGraph P x : ℝ) := by
      have h := congrArg (fun z : UnitAddCircle => -z + -z) hθ
      rw [← AddCircle.coe_neg,← AddCircle.coe_neg,← AddCircle.coe_add,← AddCircle.coe_add] at h
      convert h using 2 <;> simp [argumentHalfGraph] <;> ring
    rw [hg']
    exact argumentHalfGraph_phase hnz x

private theorem transverse_phase_zeroWinding {f : Cell → UnitAddCircle}
    (hT : TransverseFunction f)
    (hW : ∀ j : Fin 3, j ≠ 0 → ∃ ℓ : C(I, ℝ), ℓ 1 = ℓ 0 ∧
      ∀ t : I, (ℓ t : UnitAddCircle) = f (torusProjection ((t : ℝ) • coordinateUnit j))) :
    CoordinateZeroWinding f := by
  intro j
  by_cases hj : j = 0
  · subst j
    have hsurj : Function.Surjective (fun z : ℝ => (z : UnitAddCircle)) :=
      QuotientAddGroup.mk_surjective
    obtain ⟨a,ha⟩ := hsurj (f (torusProjection 0))
    refine ⟨⟨fun _ => a,continuous_const⟩,rfl,fun t => ha.trans ?_⟩
    apply hT
    intro j hj
    change ((0 : ℝ) : UnitAddCircle) = ((t : ℝ)*coordinateUnit 0 j : ℝ)
    simp [coordinateUnit,Pi.single_eq_of_ne hj]
  · exact hW j hj

/-- For every nonvanishing transverse Laurent polynomial of zero winding
in the two transverse circles the physical graph construction gives a
positive Fourier tensor with no flat levels, using the cited reflection
theorem. The only winding tests are on the original marked generators. -/
theorem graphFourier_elliptic_noFlat_of_zeroWinding
    (friedlander : Class03.FriedlanderReflectionTheorem)
    (P : Cell → ℂ) (hT : TransverseFunction P) (hP : FiniteComplexFourier P)
    (hnz : ∀ x, P x ≠ 0)
    (hW : ∀ j : Fin 3, j ≠ 0 → ∃ ℓ : C(I, ℝ), ℓ 1 = ℓ 0 ∧
      ∀ t : I, (ℓ t : UnitAddCircle) =
        nonzeroPhase (P (torusProjection ((t : ℝ) • coordinateUnit j))) (hnz _))
    (A : TrigTensor) {M : ℕ} (hM : 2 ≤ M)
    (hfreq : ∀ n ∈ A.frequencies, (n 0).natAbs + 2 ≤ M)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ψ : Cell → ℝ, TransverseFunction ψ ∧
      SmoothPeriodicScalar (fun x => ((2*ψ x : ℝ) : ℂ)) ∧
      (∀ x, fourier 1 ((2*ψ x : ℝ) : UnitAddCircle) = conj (P x)/P x) ∧
      let B := graphSymmetrize ψ (fun x => (‖P x‖^2)^M) A.field
      (∀ i j, Class31.FiniteRealFourier (fun x => B x i j)) ∧
      (∃ b > 0, RealElliptic B b) ∧ NoFlatOn B univ := by
  have hTf : TransverseFunction (fun x => nonzeroPhase (P x) (hnz x)) := by
    intro x y hxy
    simp only [nonzeroPhase_eq_argument,hT x y hxy]
  have hw := transverse_phase_zeroWinding hTf hW
  obtain ⟨ψ,hψ,hψs,hPhase⟩ := exists_smooth_zeroWinding_graphHalf P hP.smooth hnz hT hw
  exact ⟨ψ,hψ,hψs,hPhase,
    graphFourier_elliptic_noFlat_from_reflection friedlander ψ hψ hψs P hT hP hnz
      hPhase A hM hfreq ha hell⟩

end PeriodicAcoustic.Class97
