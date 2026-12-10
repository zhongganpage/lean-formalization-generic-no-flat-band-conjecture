import PeriodicAcoustic.Class35AxialSectors
import PeriodicAcoustic.CoerciveInverse

/-! The compressed weak inverse on a single axial sign. A signed
physical mass bound and a real Gårding inequality imply graph
invertibility by rotating the form. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35

/-- The fixed space of the axial sign projection. The labels 1 and -1
give the positive and negative half-graphs. -/
def axialHalfGraph (σ : ℤ) : Submodule ℂ (formGraph 0) :=
  (axialSectorGraphProjection 0 σ-1).ker

instance (σ : ℤ) : CompleteSpace (axialHalfGraph σ) :=
  (axialSectorGraphProjection 0 σ-1).isClosed_ker.completeSpace_coe

theorem axialHalfGraph_mem_iff (σ : ℤ) (u : formGraph 0) :
    u ∈ axialHalfGraph σ ↔ axialSectorGraphProjection 0 σ u = u := by
  change axialSectorGraphProjection 0 σ u-u = 0 ↔ axialSectorGraphProjection 0 σ u = u
  exact sub_eq_zero

/-- The physical value of a vector in the compressed graph. -/
def axialHalfValue (σ : ℤ) : axialHalfGraph σ →L[ℂ] CellL2 :=
  (formGraphValue 0).comp (axialHalfGraph σ).subtypeL

/-- Orthogonal compression of a graph pencil to one axial half. -/
def axialHalfCompression (σ : ℤ) (T : formGraph 0 →L[ℂ] formGraph 0) :
    axialHalfGraph σ →L[ℂ] axialHalfGraph σ :=
  (axialHalfGraph σ).orthogonalProjectionOnto.comp (T.comp (axialHalfGraph σ).subtypeL)

theorem axialHalfCompression_inner (σ : ℤ) (T : formGraph 0 →L[ℂ] formGraph 0)
    (v u : axialHalfGraph σ) :
    inner ℂ v (axialHalfCompression σ T u) = inner ℂ v.1 (T u.1) :=
  (axialHalfGraph σ).inner_orthogonalProjectionOnto_eq_of_mem_left v _

private theorem bijective_of_real_garding_and_signed
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (T : H →L[ℂ] H) (V : H →L[ℂ] K) {c B γ : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hγ : 0 < γ) (s : ℝ)
    (hRe : ∀ u, c*‖u‖^2 ≤ (inner ℂ u (T u)).re+B*‖V u‖^2)
    (hIm : ∀ u, γ*‖V u‖^2 ≤ s*(inner ℂ u (T u)).im) : Function.Bijective T := by
  let q := B/γ
  let ω : ℂ := 1-((q*s : ℝ) : ℂ)*Complex.I
  have hω : ω ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [ω,Complex.mul_re] at hre
  have hq : 0 ≤ q := div_nonneg hB hγ.le
  have hT : ComplexCoercive (ω • T) c := by
    intro u
    have he : (inner ℂ u ((ω • T) u)).re =
        (inner ℂ u (T u)).re+q*(s*(inner ℂ u (T u)).im) := by
      have hR : ω.re = 1 := by simp [ω,Complex.mul_re]
      have hI : ω.im = -(q*s) := by simp [ω,Complex.mul_im]
      rw [smul_apply,inner_smul_right,Complex.mul_re,hR,hI]
      ring
    have hqγ : q*γ = B := div_mul_cancel₀ _ hγ.ne'
    have hx := mul_le_mul_of_nonneg_left (hIm u) hq
    rw [← mul_assoc,hqγ] at hx
    rw [he]
    exact (hRe u).trans (add_le_add le_rfl hx)
  obtain ⟨hinj,hsurj⟩ := hT.bijective hc
  constructor
  · intro x y h
    exact hinj (congrArg (fun v => ω • v) h)
  · intro f
    obtain ⟨u,hu⟩ := hsurj (ω • f)
    refine ⟨u,?_⟩
    have hh := congrArg (fun v : H => ω⁻¹ • v) hu
    simpa only [smul_apply,smul_smul,inv_mul_cancel₀ hω,one_smul] using hh

/-- A signed imaginary estimate in the physical norm and a real Gårding
estimate give a bounded weak inverse in a complete form space. -/
theorem exists_weakInverse_of_signed
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (V : H →L[ℂ] K) {c B γ s : ℝ} (hc : 0 < c)
    (hB : 0 ≤ B) (hγ : 0 < γ) (hs : |s| = 1)
    (hRe : ∀ u, c*‖u‖^2 ≤ (inner ℂ u (P u)).re+B*‖V u‖^2)
    (hIm : ∀ u, γ*‖V u‖^2 ≤ s*(inner ℂ u (P u)).im) :
    ∃ S : K →L[ℂ] H,
      (∀ (f : K) (v : H), inner ℂ v (P (S f)) = inner ℂ (V v) f) ∧
      ‖V.comp S‖ ≤ γ⁻¹ ∧
      ∀ (f : K) (u : H), (∀ v : H, inner ℂ v (P u) = inner ℂ (V v) f) → u = S f := by
  have hP : Function.Bijective P := bijective_of_real_garding_and_signed P V hc hB hγ s hRe hIm
  let Q := ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr hP.1) (LinearMap.range_eq_top.mpr hP.2)
  let S := Q.symm.toContinuousLinearMap.comp V.adjoint
  have hPS (f : K) : P (S f) = V.adjoint f := Q.apply_symm_apply _
  have hweak (f : K) (v : H) : inner ℂ v (P (S f)) = inner ℂ (V v) f := by
    rw [hPS,ContinuousLinearMap.adjoint_inner_right]
  refine ⟨S,hweak,?_,fun f u h => ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hγ).le
    intro f
    change ‖V (S f)‖ ≤ γ⁻¹*‖f‖
    by_cases hzero : V (S f) = 0
    · rw [hzero,norm_zero]
      exact mul_nonneg (inv_pos.mpr hγ).le (norm_nonneg f)
    have hn : 0 < ‖V (S f)‖ := norm_pos_iff.mpr hzero
    have h := hIm (S f)
    rw [hweak] at h
    have hi : s*(inner ℂ (V (S f)) f).im ≤ ‖V (S f)‖*‖f‖ := calc
      _ ≤ |s*(inner ℂ (V (S f)) f).im| := le_abs_self _
      _ = |(inner ℂ (V (S f)) f).im| := by rw [abs_mul,hs,one_mul]
      _ ≤ ‖inner ℂ (V (S f)) f‖ := Complex.abs_im_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
    have hb : γ*‖V (S f)‖ ≤ ‖f‖ := by
      apply le_of_mul_le_mul_right _ hn
      simpa only [mul_assoc,← pow_two,mul_comm ‖f‖] using h.trans hi
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hb)
  · apply hP.1
    apply ext_inner_left ℂ
    intro v
    rw [hPS,ContinuousLinearMap.adjoint_inner_right]
    exact h v

attribute [local irreducible] axialHalfGraph axialHalfValue axialHalfCompression

/-- A signed physical lower bound makes the compressed graph pencil
    solve every physical forcing uniquely. The inverse norm here is the
physical value norm, even though the solutions lie in the form graph. -/
theorem exists_axialHalfWeakInverse_signedOrientation (σ : ℤ) (s : ℝ) (hs : |s| = 1)
    (T : formGraph 0 →L[ℂ] formGraph 0) {c B γ : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hRe : ∀ u : axialHalfGraph σ,
      c*‖u‖^2 ≤ (inner ℂ u.1 (T u.1)).re+B*‖axialHalfValue σ u‖^2)
    (hIm : ∀ u : axialHalfGraph σ,
      γ*‖axialHalfValue σ u‖^2 ≤ s*(inner ℂ u.1 (T u.1)).im) :
    ∃ S : CellL2 →L[ℂ] axialHalfGraph σ,
      (∀ (f : CellL2) (v : axialHalfGraph σ),
        inner ℂ v.1 (T (S f).1) = inner ℂ (axialHalfValue σ v) f) ∧
      ‖(axialHalfValue σ).comp S‖ ≤ γ⁻¹ ∧
      ∀ (f : CellL2) (u : axialHalfGraph σ),
        (∀ v : axialHalfGraph σ, inner ℂ v.1 (T u.1) = inner ℂ (axialHalfValue σ v) f) →
        u = S f := by
  let P : axialHalfGraph σ →L[ℂ] axialHalfGraph σ := axialHalfCompression σ T
  let V : axialHalfGraph σ →L[ℂ] CellL2 := axialHalfValue σ
  have hP (v u : axialHalfGraph σ) : inner ℂ v (P u) = inner ℂ v.1 (T u.1) :=
    axialHalfCompression_inner σ T v u
  have hRe' (u : axialHalfGraph σ) : c*‖u‖^2 ≤ (inner ℂ u (P u)).re+B*‖V u‖^2 :=
    (hP u u).symm ▸ hRe u
  have hIm' (u : axialHalfGraph σ) : γ*‖V u‖^2 ≤ s*(inner ℂ u (P u)).im :=
    (hP u u).symm ▸ hIm u
  have hSol :
      ∃ S : CellL2 →L[ℂ] axialHalfGraph σ,
        (∀ (f : CellL2) (v : axialHalfGraph σ), inner ℂ v (P (S f)) = inner ℂ (V v) f) ∧
        ‖V.comp S‖ ≤ γ⁻¹ ∧
        ∀ (f : CellL2) (u : axialHalfGraph σ),
          (∀ v : axialHalfGraph σ, inner ℂ v (P u) = inner ℂ (V v) f) → u = S f :=
    @exists_weakInverse_of_signed (axialHalfGraph σ) CellL2
      inferInstance (Submodule.innerProductSpace _) inferInstance inferInstance inferInstance inferInstance
      P V c B γ s hc hB hγ hs hRe' hIm'
  obtain ⟨S,hweak,hNorm,hUnique⟩ := hSol
  exact ⟨S,fun f v => (hP v (S f)).symm.trans (hweak f v),hNorm,
    fun f u h => hUnique f u (fun v => (hP v u).trans (h v))⟩

/-- Specialize the orientation to the sign of the axial graph. -/
theorem exists_axialHalfWeakInverse (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (T : formGraph 0 →L[ℂ] formGraph 0) {c B γ : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hRe : ∀ u : axialHalfGraph σ,
      c*‖u‖^2 ≤ (inner ℂ u.1 (T u.1)).re+B*‖axialHalfValue σ u‖^2)
    (hIm : ∀ u : axialHalfGraph σ,
      γ*‖axialHalfValue σ u‖^2 ≤ (σ : ℝ)*(inner ℂ u.1 (T u.1)).im) :
    ∃ S : CellL2 →L[ℂ] axialHalfGraph σ,
      (∀ (f : CellL2) (v : axialHalfGraph σ),
        inner ℂ v.1 (T (S f).1) = inner ℂ (axialHalfValue σ v) f) ∧
      ‖(axialHalfValue σ).comp S‖ ≤ γ⁻¹ ∧
      ∀ (f : CellL2) (u : axialHalfGraph σ),
        (∀ v : axialHalfGraph σ, inner ℂ v.1 (T u.1) = inner ℂ (axialHalfValue σ v) f) →
        u = S f :=
  exists_axialHalfWeakInverse_signedOrientation σ (σ : ℝ)
    (by rcases hσ with hσ | hσ <;> norm_num [hσ]) T hc hB hγ hRe hIm

/-- The two physical inverse operators obey the adjoint pairing when
their parent pencils have conjugate weak pairings. -/
theorem axialHalfWeakInverse_value_adjoint_pairing
    (σ : ℤ) (T U : formGraph 0 →L[ℂ] formGraph 0)
    (hAdj : ∀ v u : formGraph 0, inner ℂ v (T u) = star (inner ℂ u (U v)))
    (S R : CellL2 →L[ℂ] axialHalfGraph σ)
    (hS : ∀ (f : CellL2) (v : axialHalfGraph σ),
      inner ℂ v.1 (T (S f).1) = inner ℂ (axialHalfValue σ v) f)
    (hR : ∀ (f : CellL2) (v : axialHalfGraph σ),
      inner ℂ v.1 (U (R f).1) = inner ℂ (axialHalfValue σ v) f)
    (g f : CellL2) :
    inner ℂ g (axialHalfValue σ (S f)) = inner ℂ (axialHalfValue σ (R g)) f := by
  rw [← hS f (R g),hAdj,hR g (S f)]
  exact (inner_conj_symm g (axialHalfValue σ (S f))).symm

end PeriodicAcoustic.Class38
