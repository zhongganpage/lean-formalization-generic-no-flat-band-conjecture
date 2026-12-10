import PeriodicAcoustic.Class38FiniteReferenceSigned
import PeriodicAcoustic.Class38DegreeTwoBudget
import PeriodicAcoustic.Class37SmoothSameSignWeighted

/-! Signed physical gap at real axial phase pi. The half shift changes
the axial anticommutator by a bounded, sign-independent mass term. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

def halfShiftPhase (b : TransversePhase) (τ : ℝ) : Fin 3 → ℂ :=
  alignedShift (linkedPhase b 0 0) (linkedDirection 0) ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)

def halfShiftSign (r : ℤ) : ℝ := if 0 ≤ r then 1 else -1

theorem abs_halfShiftSign (r : ℤ) : |halfShiftSign r| = 1 := by
  unfold halfShiftSign
  split <;> norm_num

private theorem halfShiftSign_mul_row_ge (r : ℤ) : 1 ≤ halfShiftSign r*(2*(r:ℝ)+1) := by
  unfold halfShiftSign
  by_cases h : 0 ≤ r
  · rw [ite_eq_left h,one_mul]
    have hr : 0 ≤ (r:ℝ) := by exact_mod_cast h
    linarith only [hr]
  · rw [ite_eq_right h,neg_one_mul]
    have hr : (r:ℝ) ≤ -1 := by exact_mod_cast (show r ≤ (-1:ℤ) by omega)
    linarith only [hr]

private theorem axialMul_inner_swap (α : Cell → ℝ) (hα : Continuous α) (v u : CellL2) :
    inner ℂ (axialProfileMultiplier α hα v) u = inner ℂ v (axialProfileMultiplier α hα u) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards
    [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 u,
      fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 v] with x hu hv
  change axialProfileMultiplier α hα u x = (α x : ℂ)*u x at hu
  change axialProfileMultiplier α hα v x = (α x : ℂ)*v x at hv
  simp only [hu,hv,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

private theorem imag_inner_self_of_symmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (hT : T.toLinearMap.IsSymmetric) (v : H) : (inner ℂ v (T v)).im = 0 := by
  have h := congrArg Complex.im ((inner_conj_symm (T v) v).trans (hT v v))
  change (conj (inner ℂ v (T v))).im = (inner ℂ v (T v)).im at h
  simp only [Complex.conj_im] at h
  linarith only [h]

/-- The imaginary part at phase pi plus i times the height is exactly the
unshifted momentum anticommutator and the bounded pi correction. -/
theorem halfShiftPencil_im_diagonal (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E τ : ℝ)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) (u : formGraph 0) :
    (inner ℂ u (complexPencilWithPotential (stationaryField α G 0) hA E W (halfShiftPhase b τ) u)).im =
      τ*(axialAnticommutatorValue (axialProfileMultiplier α hα) u +
        2*Real.pi*(inner ℂ (formGraphValue 0 u) (axialProfileMultiplier α hα (formGraphValue 0 u))).re) := by
  let R := formPencil (stationaryField 0 G 0) hB E (linkedPhase b 0 0)
  let M := axialProfileMultiplier α hα
  let f := formGraphValue 0 u
  let g := formGraphGrad 0 0 u
  have hR : (inner ℂ u (R u)).im = 0 := imag_inner_self_of_symmetric R
    (Inertia.formPencil_symmetric _ hB (stationaryField_symmetric 0 G 0 hG) E _) u
  have hM : M.toLinearMap.IsSymmetric := axialMul_inner_swap α hα
  have hW' := imag_inner_self_of_symmetric W
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hW) f
  have hCross : (inner ℂ g (M f)).im = -(inner ℂ f (M g)).im := by
    have h := congrArg Complex.im ((inner_conj_symm (M g) f).trans (hM g f))
    change (conj (inner ℂ f (M g))).im = (inner ℂ g (M f)).im at h
    simpa only [Complex.conj_im] using h.symm
  have hf₀ : (inner ℂ (formGraphValue 0 u) (M (formGraphValue 0 u))).im = 0 :=
    imag_inner_self_of_symmetric M hM f
  have hg₀ : (inner ℂ (formGraphGrad 0 0 u) (M (formGraphGrad 0 0 u))).im = 0 :=
    imag_inner_self_of_symmetric M hM g
  have hCross' : (inner ℂ (formGraphGrad 0 0 u) (M (formGraphValue 0 u))).im =
      -(inner ℂ (formGraphValue 0 u) (M (formGraphGrad 0 0 u))).im := hCross
  rw [inner_complexPencilWithPotential,halfShiftPhase,
    stationaryField_linkedPencil_axial_split α hα G hG b 0 hA hB E _ u u]
  change (inner ℂ u (R u) +
    inner ℂ (axialShiftedMomentum (conj ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)) u)
      (M (axialShiftedMomentum ((Real.pi:ℂ)+(τ:ℂ)*Complex.I) u)) +
    inner ℂ f (W f)).im =
      τ*((inner ℂ g (M f)).re+(inner ℂ f (M g)).re+2*Real.pi*(inner ℂ f (M f)).re)
  simp only [axialShiftedMomentum,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_conj,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,hR,hW',hf₀,hg₀,hCross']
  ring

theorem halfShiftPencil_signed_row (a₀ : ℝ) (ha₀ : 0 < a₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField (fun _ => a₀) G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) (r : ℤ) (u : formGraph 0)
    (hu : axialProjection r u = u) :
    τ*(2*Real.pi*a₀)*‖formGraphValue 0 u‖^2 ≤ halfShiftSign r*
      (inner ℂ u (complexPencilWithPotential (stationaryField (fun _ => a₀) G 0) hA E W
        (halfShiftPhase b τ) u)).im := by
  rw [halfShiftPencil_im_diagonal (fun _ => a₀) continuous_const G hG b hA hB E τ W hW u,
    axialAnticommutatorValue_of_axialProjection_self _ continuous_const r u hu]
  let f := formGraphValue 0 u
  let x := (inner ℂ f (axialProfileMultiplier (fun _ => a₀) continuous_const f)).re
  have hfloor : a₀*‖f‖^2 ≤ x := axialProfileMultiplier_floor_of_pointwise continuous_const (fun _ => le_rfl) f
  have hx : 0 ≤ x := (mul_nonneg ha₀.le (sq_nonneg _)).trans hfloor
  change τ*(2*Real.pi*a₀)*‖f‖^2 ≤ halfShiftSign r*(τ*((4*Real.pi*(r:ℝ))*x+2*Real.pi*x))
  calc
    _ = (τ*(2*Real.pi))*(a₀*‖f‖^2) := by ring
    _ ≤ (τ*(2*Real.pi))*x := mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ ≤ (τ*(2*Real.pi))*(halfShiftSign r*(2*(r:ℝ)+1)*x) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (halfShiftSign_mul_row_ge r) hx) (by positivity)
    _ = _ := by ring

theorem halfShiftPencil_signed_outer
    (α : Cell → ℝ) (hα : Continuous α) {a A a₀ : ℝ} (ha : 0 < a)
    (hFloor : ∀ x, a ≤ α x) (hCap : ∀ x, |α x| ≤ A)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j:ℝ)|^2*e j))
    (hLag : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (W : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) {N : ℕ}
    (hN : axialSameSignError N e ≤ a) (hRadius : a*((N:ℝ)+1)-A ≥ a₀)
    (σ : ℝ) (hσ : |σ| = 1) {S : Set ℤ}
    (hOuter : ∀ r ∈ S, N+1 ≤ r.natAbs)
    (hSign : ∀ r ∈ S, σ*axialLabelMomentum r = |axialLabelMomentum r|)
    {u : formGraph 0} (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    τ*(2*Real.pi*a₀)*‖formGraphValue 0 u‖^2 ≤ σ*
      (inner ℂ u (complexPencilWithPotential (stationaryField α G 0) hA E W
        (halfShiftPhase b τ) u)).im := by
  let f := formGraphValue 0 u
  let T := axialProfileMultiplier α hα
  let x := (inner ℂ f (T f)).re
  have hA₁ : 0 ≤ A := (abs_nonneg _).trans (hCap 0)
  have hRef := axial_anticommutator_lower_of_lag_envelope T
    (axialProfileMultiplier_floor_of_pointwise hα hFloor) e he hMoment hLag σ hOuter hSign hu
  have hMass := outer_axialMomentumMass_lower (N := N) (u := u) (by
    intro n hn
    apply hu n
    intro hs
    have hInt := hOuter (n 0) hs
    have hI : n 0 ∈ Icc (-(N:ℤ)) (N:ℤ) := not_not.mp hn
    have hI' : (-(N:ℤ) ≤ n 0 ∧ n 0 ≤ (N:ℤ)) := hI
    omega)
  have hMass₀ : 0 ≤ axialMomentumMass u := (mul_nonneg (by positivity) (sq_nonneg _)).trans hMass
  have hAB : ‖T‖ ≤ A := axialProfileMultiplier_opNorm_le_cap α hα hA₁ hCap
  have hAbs : |x| ≤ A*‖f‖^2 := calc
    _ ≤ ‖inner ℂ f (T f)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖f‖*‖T f‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖*(A*‖f‖) := mul_le_mul_of_nonneg_left
      ((T.le_opNorm f).trans (mul_le_mul_of_nonneg_right hAB (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  have hCorr : -(A*‖f‖^2) ≤ σ*x := by
    apply (abs_le.mp ?_).1
    simpa only [abs_mul,hσ,one_mul] using hAbs
  have hPrincipal : (2*Real.pi*((N:ℝ)+1))*a*‖f‖^2 ≤ σ*axialAnticommutatorValue T u := calc
    _ = a*((2*Real.pi*((N:ℝ)+1))*‖f‖^2) := by ring
    _ ≤ a*axialMomentumMass u := mul_le_mul_of_nonneg_left hMass ha.le
    _ ≤ (2*a-axialSameSignError N e)*axialMomentumMass u :=
      mul_le_mul_of_nonneg_right (by linarith only [hN]) hMass₀
    _ ≤ _ := hRef
  rw [halfShiftPencil_im_diagonal α hα G hG b hA hB E τ W hW u]
  change τ*(2*Real.pi*a₀)*‖f‖^2 ≤ σ*(τ*(axialAnticommutatorValue T u+2*Real.pi*x))
  calc
    _ = (τ*(2*Real.pi))*(a₀*‖f‖^2) := by ring
    _ ≤ (τ*(2*Real.pi))*((a*((N:ℝ)+1)-A)*‖f‖^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRadius (sq_nonneg _)) (by positivity)
    _ = τ*((2*Real.pi*((N:ℝ)+1))*a*‖f‖^2+(2*Real.pi)*(-(A*‖f‖^2))) := by ring
    _ ≤ τ*(σ*axialAnticommutatorValue T u+(2*Real.pi)*(σ*x)) :=
      mul_le_mul_of_nonneg_left (add_le_add hPrincipal
        (mul_le_mul_of_nonneg_left hCorr (by positivity))) hτ
    _ = _ := by ring

end PeriodicAcoustic.Class39
