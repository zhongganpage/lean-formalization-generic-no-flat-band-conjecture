import PeriodicAcoustic.Class38PhysicalHalfInverse
import PeriodicAcoustic.Class38HalfAdjoint

/-! The direct sum of the two signed half resolvents gives the physical
outer reference. Its adjoint is the reference at the conjugate phase. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace

private theorem graph_eq_of_coeff {u v : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n =
      mFourierCoeff (formGraphValue 0 v) n) : u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem axialSectorGraphProjection_half_self (σ : ℤ) (u : axialHalfGraph σ) :
    axialSectorGraphProjection 0 σ u.1 = u.1 :=
  (axialHalfGraph_mem_iff σ u.1).mp u.property

theorem axialSectorGraphProjection_half_other {σ ρ : ℤ} (h : σ ≠ ρ)
    (u : axialHalfGraph ρ) : axialSectorGraphProjection 0 σ u.1 = 0 := by
  apply graph_eq_of_coeff
  simp only [map_zero,← coefficientCLM_apply,map_zero]
  intro n
  rw [coefficientCLM_apply,axialSectorGraphProjection_value_coeff]
  by_cases hn : axialSectorLabel n = σ
  · rw [ite_eq_left hn,← axialSectorGraphProjection_half_self ρ u,
      axialSectorGraphProjection_value_coeff,ite_eq_right (hn ▸ h)]
  · rw [ite_eq_right hn]

theorem axialHalfGraph_outer {σ : ℤ} (hσ : σ ≠ 0) (u : axialHalfGraph σ) :
    axialBandGraphProjection 0 u.1 = 0 := by
  apply graph_eq_of_coeff
  simp only [map_zero,← coefficientCLM_apply,map_zero]
  intro n
  rw [coefficientCLM_apply,axialBandGraphProjection_value_coeff]
  change (if |n 0| ≤ (0 : ℤ) then mFourierCoeff (formGraphValue 0 u.1) n else 0) = 0
  by_cases hn : |n 0| ≤ (0 : ℤ)
  · have hz : n 0 = 0 := abs_nonpos_iff.mp hn
    have hs := (axialSectorLabel_eq_zero_iff n).mpr hz
    rw [ite_eq_left hn,← axialSectorGraphProjection_half_self σ u,
      axialSectorGraphProjection_value_coeff,ite_eq_right (hs ▸ Ne.symm hσ)]
  · rw [ite_eq_right hn]

def outerReferenceGraph (Splus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1)) : CellL2 →L[ℂ] formGraph 0 :=
  (axialHalfGraph 1).subtypeL.comp Splus + (axialHalfGraph (-1)).subtypeL.comp Sminus

def outerReferenceValue (Splus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1)) : CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp (outerReferenceGraph Splus Sminus)

def outerDiagonalPairing (T : formGraph 0 →L[ℂ] formGraph 0) (v u : formGraph 0) : ℂ :=
  inner ℂ (positiveAxialPart v) (T (positiveAxialPart u)) +
    inner ℂ (negativeAxialPart v) (T (negativeAxialPart u))

def IsAxialHalfWeakInverse (σ : ℤ) (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : CellL2 →L[ℂ] axialHalfGraph σ) : Prop :=
  ∀ (f : CellL2) (v : axialHalfGraph σ), inner ℂ v.1 (T (S f).1) =
    inner ℂ (axialHalfValue σ v) f

theorem outerReferenceGraph_positive (Splus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1)) (f : CellL2) :
    positiveAxialPart (outerReferenceGraph Splus Sminus f) = (Splus f).1 := by
  change positiveAxialPart ((Splus f).1+(Sminus f).1) = (Splus f).1
  rw [map_add,axialSectorGraphProjection_half_self,
    axialSectorGraphProjection_half_other (by norm_num : (1:ℤ) ≠ -1),add_zero]

theorem outerReferenceGraph_negative (Splus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1)) (f : CellL2) :
    negativeAxialPart (outerReferenceGraph Splus Sminus f) = (Sminus f).1 := by
  change negativeAxialPart ((Splus f).1+(Sminus f).1) = (Sminus f).1
  rw [map_add,axialSectorGraphProjection_half_other (by norm_num : (-1:ℤ) ≠ 1),
    axialSectorGraphProjection_half_self,zero_add]

theorem outerReferenceGraph_outer (Splus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1)) (f : CellL2) :
    axialBandGraphProjection 0 (outerReferenceGraph Splus Sminus f) = 0 := by
  change axialBandGraphProjection 0 ((Splus f).1+(Sminus f).1) = 0
  rw [map_add,axialHalfGraph_outer (by norm_num : (1:ℤ) ≠ 0),
    axialHalfGraph_outer (by norm_num : (-1:ℤ) ≠ 0),add_zero]

theorem outerReferenceValue_apply (Splus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1)) (f : CellL2) :
    outerReferenceValue Splus Sminus f = axialHalfValue 1 (Splus f)+axialHalfValue (-1) (Sminus f) := by
  change formGraphValue 0 ((Splus f).1+(Sminus f).1) = _
  exact map_add _ _ _

theorem outerReferenceGraph_weak (T : formGraph 0 →L[ℂ] formGraph 0)
    (Splus : CellL2 →L[ℂ] axialHalfGraph 1) (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1))
    (hp : IsAxialHalfWeakInverse 1 T Splus) (hm : IsAxialHalfWeakInverse (-1) T Sminus)
    (f : CellL2) (v : formGraph 0) (hv : axialBandGraphProjection 0 v = 0) :
    outerDiagonalPairing T v (outerReferenceGraph Splus Sminus f) =
      inner ℂ (formGraphValue 0 v) f := by
  let vp : axialHalfGraph 1 := ⟨positiveAxialPart v,
    (axialHalfGraph_mem_iff 1 _).mpr (axialSectorGraphProjection_idempotent 0 1 v)⟩
  let vm : axialHalfGraph (-1) := ⟨negativeAxialPart v,
    (axialHalfGraph_mem_iff (-1) _).mpr (axialSectorGraphProjection_idempotent 0 (-1) v)⟩
  rw [outerDiagonalPairing,outerReferenceGraph_positive,outerReferenceGraph_negative]
  change inner ℂ vp.1 (T (Splus f).1)+inner ℂ vm.1 (T (Sminus f).1) = _
  rw [hp f vp,hm f vm,← inner_add_left]
  congr 1
  change formGraphValue 0 (positiveAxialPart v)+formGraphValue 0 (negativeAxialPart v) = _
  rw [← map_add,positive_negative_axialParts_sum hv]

theorem outerReferenceGraph_eq_of_weak (T : formGraph 0 →L[ℂ] formGraph 0)
    (Splus : CellL2 →L[ℂ] axialHalfGraph 1) (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1))
    (hp : IsAxialHalfWeakInverse 1 T Splus) (hm : IsAxialHalfWeakInverse (-1) T Sminus)
    {γ s : ℝ} (hγ : 0 < γ)
    (hP : ∀ v : axialHalfGraph 1, γ*‖axialHalfValue 1 v‖^2 ≤
      s * (inner ℂ v.1 (T v.1)).im)
    (hM : ∀ v : axialHalfGraph (-1), γ*‖axialHalfValue (-1) v‖^2 ≤
      -s * (inner ℂ v.1 (T v.1)).im)
    (f : CellL2) (u : formGraph 0) (hu : axialBandGraphProjection 0 u = 0)
    (heq : ∀ v : formGraph 0, axialBandGraphProjection 0 v = 0 →
      outerDiagonalPairing T v u = inner ℂ (formGraphValue 0 v) f) :
    u = outerReferenceGraph Splus Sminus f := by
  let w := u-outerReferenceGraph Splus Sminus f
  have hw : axialBandGraphProjection 0 w = 0 := by
    rw [map_sub,hu,outerReferenceGraph_outer,sub_zero]
  have hw_eq (v : formGraph 0) (hv : axialBandGraphProjection 0 v = 0) :
      outerDiagonalPairing T v w = 0 := by
    have hx := heq v hv
    have hy := outerReferenceGraph_weak T Splus Sminus hp hm f v hv
    rw [← hy,outerDiagonalPairing] at hx
    simp only [w,outerDiagonalPairing,map_sub,inner_sub_right]
    rw [sub_add_sub_comm,hx]
    exact sub_self _
  let wp : axialHalfGraph 1 := ⟨positiveAxialPart w,
    (axialHalfGraph_mem_iff 1 _).mpr (axialSectorGraphProjection_idempotent 0 1 w)⟩
  let wm : axialHalfGraph (-1) := ⟨negativeAxialPart w,
    (axialHalfGraph_mem_iff (-1) _).mpr (axialSectorGraphProjection_idempotent 0 (-1) w)⟩
  have hwp := hw_eq wp.1 (axialHalfGraph_outer (by decide : (1:ℤ) ≠ 0) wp)
  rw [outerDiagonalPairing,axialSectorGraphProjection_half_self,
    axialSectorGraphProjection_half_other (by decide : (-1:ℤ) ≠ 1),
    inner_zero_left,add_zero] at hwp
  have hwm := hw_eq wm.1 (axialHalfGraph_outer (by decide : (-1:ℤ) ≠ 0) wm)
  rw [outerDiagonalPairing,axialSectorGraphProjection_half_other (by decide : (1:ℤ) ≠ -1),
    axialSectorGraphProjection_half_self,inner_zero_left,zero_add] at hwm
  have hz (σ : ℤ) (v : axialHalfGraph σ) (h : γ*‖axialHalfValue σ v‖^2 ≤ 0) : v.1 = 0 := by
    apply formGraph_zero_of_value_zero 0
    change axialHalfValue σ v = 0
    apply norm_eq_zero.mp
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hγ (sq_pos_of_ne_zero hn))
  change inner ℂ wp.1 (T wp.1) = 0 at hwp
  change inner ℂ wm.1 (T wm.1) = 0 at hwm
  have hzplus : wp.1 = 0 := hz 1 wp (by simpa only [hwp,Complex.zero_im,mul_zero] using hP wp)
  have hzminus : wm.1 = 0 := hz (-1) wm (by simpa only [hwm,Complex.zero_im,mul_zero] using hM wm)
  have hwn := positive_negative_axialParts_sum hw
  change wp.1+wm.1 = w at hwn
  rw [hzplus,hzminus,add_zero] at hwn
  exact sub_eq_zero.mp hwn.symm

theorem outerReferenceValue_norm_le (T : formGraph 0 →L[ℂ] formGraph 0)
    (Splus : CellL2 →L[ℂ] axialHalfGraph 1) (Sminus : CellL2 →L[ℂ] axialHalfGraph (-1))
    (hp : IsAxialHalfWeakInverse 1 T Splus) (hm : IsAxialHalfWeakInverse (-1) T Sminus)
    {γ s : ℝ} (hγ : 0 < γ) (hs : |s| = 1)
    (hP : ∀ v : axialHalfGraph 1, γ*‖axialHalfValue 1 v‖^2 ≤
      s * (inner ℂ v.1 (T v.1)).im)
    (hM : ∀ v : axialHalfGraph (-1), γ*‖axialHalfValue (-1) v‖^2 ≤
      -s * (inner ℂ v.1 (T v.1)).im) : ‖outerReferenceValue Splus Sminus‖ ≤ γ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le)
  intro f
  let u := outerReferenceGraph Splus Sminus f
  let uplus := axialHalfValue 1 (Splus f)
  let uminus := axialHalfValue (-1) (Sminus f)
  have hu : axialBandGraphProjection 0 u = 0 := outerReferenceGraph_outer Splus Sminus f
  have hsplit : formGraphValue 0 u = uplus+uminus := outerReferenceValue_apply Splus Sminus f
  have hsign : formGraphValue 0 (outerAxialSign u) = uplus-uminus := by
    rw [outerAxialSign,map_sub]
    dsimp only [u]
    rw [outerReferenceGraph_positive,outerReferenceGraph_negative]
    rfl
  have hsep : Disjoint (Ioi (0 : ℤ)) (Iio (0 : ℤ)) := by
    apply Set.disjoint_left.mpr
    intro n h j
    change 0 < n at h
    change n < 0 at j
    omega
  have huv : inner ℂ uplus uminus = 0 := inner_eq_zero_of_disjoint_axialSupport hsep
    (axialHalfValue_support_positive _) (axialHalfValue_support_negative _)
  have hsq : ‖formGraphValue 0 u‖^2 = ‖uplus‖^2+‖uminus‖^2 := by
    rw [hsplit]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero uplus uminus huv
  have hpair := add_le_add (hP (Splus f)) (hM (Sminus f))
  rw [hp f (Splus f),hm f (Sminus f),← mul_add] at hpair
  change γ*(‖uplus‖^2+‖uminus‖^2) ≤ s*(inner ℂ uplus f).im + -s*(inner ℂ uminus f).im at hpair
  have hcombined : γ*‖formGraphValue 0 u‖^2 ≤
      s*(inner ℂ (formGraphValue 0 (outerAxialSign u)) f).im := by
    rw [hsq,hsign,inner_sub_left,Complex.sub_im]
    linarith only [hpair]
  have hc := Complex.abs_im_le_norm (inner ℂ (formGraphValue 0 (outerAxialSign u)) f)
  have hbound : γ*‖formGraphValue 0 u‖^2 ≤ ‖formGraphValue 0 u‖*‖f‖ := calc
    _ ≤ s*(inner ℂ (formGraphValue 0 (outerAxialSign u)) f).im := hcombined
    _ ≤ |s*(inner ℂ (formGraphValue 0 (outerAxialSign u)) f).im| := le_abs_self _
    _ ≤ ‖inner ℂ (formGraphValue 0 (outerAxialSign u)) f‖ := by
      simpa only [abs_mul,hs,one_mul] using hc
    _ ≤ ‖formGraphValue 0 u‖*‖f‖ := by
      rw [← outerAxialSign_value_norm hu]
      exact norm_inner_le_norm _ _
  change ‖formGraphValue 0 u‖ ≤ γ⁻¹*‖f‖
  rcases eq_or_lt_of_le (norm_nonneg (formGraphValue 0 u)) with h | h
  · rw [← h]
    positivity
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ hγ).mpr
    apply le_of_mul_le_mul_right _ h
    nlinarith only [hbound]

theorem outerReferenceValue_adjoint (T U : formGraph 0 →L[ℂ] formGraph 0)
    (hAdj : ∀ v u, inner ℂ v (T u) = star (inner ℂ u (U v)))
    (Splus Rplus : CellL2 →L[ℂ] axialHalfGraph 1)
    (Sminus Rminus : CellL2 →L[ℂ] axialHalfGraph (-1))
    (hp : IsAxialHalfWeakInverse 1 T Splus) (hm : IsAxialHalfWeakInverse (-1) T Sminus)
    (gp : IsAxialHalfWeakInverse 1 U Rplus) (gm : IsAxialHalfWeakInverse (-1) U Rminus) :
    (outerReferenceValue Splus Sminus).adjoint = outerReferenceValue Rplus Rminus := by
  ext1 g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  have he : inner ℂ g (outerReferenceValue Splus Sminus f) =
      inner ℂ (outerReferenceValue Rplus Rminus g) f := by
    rw [outerReferenceValue_apply,outerReferenceValue_apply,inner_add_right,inner_add_left,
      axialHalfWeakInverse_value_adjoint_pairing 1 T U hAdj Splus Rplus hp gp,
      axialHalfWeakInverse_value_adjoint_pairing (-1) T U hAdj Sminus Rminus hm gm]
  have hh := congrArg (conj : ℂ → ℂ) he
  simpa only [inner_conj_symm] using hh

end PeriodicAcoustic.Class38
