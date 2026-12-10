import PeriodicAcoustic.PassiveRankOneReduction
import PeriodicAcoustic.ConstantPotential
import PeriodicAcoustic.LocalZeros
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! In rank one, the active lower-dimensional pencil omits every prescribed
energy on the real active phase line. A scalar Liouville transform and the
coordinate Thomas estimate also give countability of the bad active phases. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def rankOneIdentityMatrix (i j : Fin 3) : ℝ := if i = j then 1 else 0

private theorem rankOneIdentity_symmetric (i j : Fin 3) :
    rankOneIdentityMatrix i j = rankOneIdentityMatrix j i := by
  simp only [rankOneIdentityMatrix,eq_comm (a := i) (b := j)]

private def rankOneIdentityTensor : TrigTensor := constantTensor rankOneIdentityMatrix rankOneIdentity_symmetric

private theorem rankOneIdentity_entry (x : Cell) (i j : Fin 3) :
    rankOneIdentityTensor.field x i j = if i = j then 1 else 0 :=
  constantTensor_field _ _ x i j

private theorem rankOneIdentity_elliptic : RealElliptic rankOneIdentityTensor.field 1 := by
  intro x v
  simp [rankOneIdentity_entry,ite_mul,sq]

/-- The holomorphic active line is the complexification of `rankOnePhase`. -/
def rankOneComplexPhase (j : Fin 3) (z : ℂ) : Fin 3 → ℂ := fun i => if i = j then z else 0

private theorem rankOneIdentity_symbol (j : Fin 3) (τ E : ℝ) (n : Index) :
    (complexConstantSymbol rankOneIdentityMatrix
      (rankOneComplexPhase j ((Real.pi : ℂ)+(τ : ℂ)*Complex.I)) n - (E : ℂ)).im =
      2*Real.pi*τ*(2*(n j : ℝ)+1) := by
  let z := rankOneComplexPhase j ((Real.pi : ℂ)+(τ : ℂ)*Complex.I)
  have hdiag (i l : Fin 3) :
      complexMomentum z n i * (rankOneIdentityMatrix i l : ℂ) * complexMomentum z n l =
        if l = i then complexMomentum z n i ^ 2 else 0 := by
    by_cases h : l = i
    · subst l
      simp [rankOneIdentityMatrix,pow_two]
    · simp [rankOneIdentityMatrix,h,Ne.symm h]
  have him (i : Fin 3) : (complexMomentum z n i ^ 2).im =
      if i = j then 2*Real.pi*τ*(2*(n j : ℝ)+1) else 0 := by
    by_cases h : i = j
    · subst i
      simp [z,complexMomentum,rankOneComplexPhase,pow_two,Complex.mul_im,Complex.mul_re,
        Complex.add_re,Complex.add_im]
      ring
    · simp [z,complexMomentum,rankOneComplexPhase,h,pow_two,Complex.mul_im,Complex.mul_re]
  change (complexConstantSymbol rankOneIdentityMatrix z n - (E : ℂ)).im = _
  simp only [complexConstantSymbol,hdiag,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.im_sum,him]

private theorem rankOneIdentity_symbol_lower (j : Fin 3) (τ E : ℝ) (n : Index) :
    2*Real.pi*|τ| ≤ ‖complexConstantSymbol rankOneIdentityMatrix
      (rankOneComplexPhase j ((Real.pi : ℂ)+(τ : ℂ)*Complex.I)) n - (E : ℂ)‖ := by
  have hodd : (1 : ℤ) ≤ |2*n j+1| := by
    have hn : 2*n j+1 ≠ 0 := by omega
    exact Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  have hodd' : (1 : ℝ) ≤ |2*(n j : ℝ)+1| := by exact_mod_cast hodd
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [rankOneIdentity_symbol,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hodd'
    (by positivity : 0 ≤ 2*Real.pi*|τ|)

private theorem rankOneIdentity_injective (j : Fin 3) (W : CellL2 →L[ℂ] CellL2)
    (E τ : ℝ) (hτ : ‖W‖ < 2*Real.pi*|τ|) :
    Function.Injective (complexPencilWithPotential rankOneIdentityTensor.field
      rankOneIdentityTensor.boundedField E W (rankOneComplexPhase j ((Real.pi : ℂ)+(τ : ℂ)*Complex.I))) := by
  let z := rankOneComplexPhase j ((Real.pi : ℂ)+(τ : ℂ)*Complex.I)
  let P := complexPencilWithPotential rankOneIdentityTensor.field rankOneIdentityTensor.boundedField E W z
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change P u = 0 at hu
  obtain ⟨T,hT,hTU⟩ := fourier_perturbation_norm_le W
  let f := formGraphValue 0 u
  apply formGraph_zero_of_value_zero 0 u
  change f = 0
  apply mFourierBasis.repr.injective
  rw [map_zero]
  refine eq_zero_of_diagonal_and_bounded_perturbation
    (fun n => complexConstantSymbol rankOneIdentityMatrix z n - (E : ℂ)) (2*Real.pi*|τ|)
    (rankOneIdentity_symbol_lower j τ E) T (hT.trans_lt hτ) _ ?_
  intro n
  have he : inner ℂ (fourierGraphMode n) (P u) = 0 := by rw [hu,inner_zero_right]
  change inner ℂ (fourierGraphMode n) (complexPencilWithPotential
    (constantTensor rankOneIdentityMatrix rankOneIdentity_symmetric).field
    (constantTensor rankOneIdentityMatrix rankOneIdentity_symmetric).boundedField E W z u) = 0 at he
  rw [inner_complexPencilWithPotential,constantTensor_inner_complexFormPencil,
    fourierGraphMode_value,← HilbertBasis.repr_apply_apply] at he
  rw [hTU f]
  change _ = -(mFourierBasis.repr (W f) n)
  rw [mFourierBasis_repr]
  exact eq_neg_of_add_eq_zero_left he

/-- A bounded operator in the scalar fibre allows at most countably many
real phases on any marked coordinate line at a fixed energy. -/
private theorem rankOneIdentity_phase_countable (j : Fin 3) (W : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    {t : ℝ | PresentWithPotential rankOneIdentityTensor.field W (rankOnePhase j t) E}.Countable := by
  let τ := (‖W‖+1)/(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  have ht : 0 < τ := div_pos (by positivity) hp
  have hτ : ‖W‖ < 2*Real.pi*|τ| := by
    rw [abs_of_pos ht,mul_comm,div_mul_cancel₀ _ hp.ne']
    linarith
  let H : Set (Fin 3 → ℂ) := {z | ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential
    rankOneIdentityTensor.field rankOneIdentityTensor.boundedField E W z u = 0}
  have hH : HasLocalHolomorphicTests H := potential_kernel_locus_hasLocalHolomorphicTests
    rankOneIdentityTensor.field rankOneIdentityTensor.boundedField 1 zero_lt_one rankOneIdentity_elliptic E W
  have hf (z : ℂ) : AnalyticAt ℂ (rankOneComplexPhase j) z := by
    apply AnalyticAt.pi
    intro i
    change AnalyticAt ℂ (fun w : ℂ => if i = j then w else 0) z
    by_cases h : i = j
    · simp only [h,ite_true]
      exact analyticAt_id
    · simpa only [ite_eq_right h] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  have hmiss : (Real.pi : ℂ)+(τ : ℂ)*Complex.I ∉ rankOneComplexPhase j ⁻¹' H := by
    rintro ⟨u,hu,hku⟩
    apply hu
    apply rankOneIdentity_injective j W E τ hτ
    exact hku.trans (map_zero _).symm
  apply ((hH.preimage_line _ hf).countable_real_trace_of_omitted ⟨_,hmiss⟩).mono
  intro t ht
  have heq : rankOneComplexPhase j (t : ℂ) = fun i => (rankOnePhase j t i : ℂ) := by
    funext i
    by_cases h : i = j <;> simp [rankOneComplexPhase,rankOnePhase,h]
  change rankOneComplexPhase j (t : ℂ) ∈ H
  rw [heq]
  exact (presentWithPotential_iff_real_pencil rankOneIdentityTensor.field
    rankOneIdentityTensor.boundedField W E (rankOnePhase j t)).mp ht

/-- The Laplacian with a bounded zero-order operator has only countably many
phases on each coordinate line at a fixed energy. -/
theorem laplacian_potential_rankOnePhase_countable (j : Fin 3) (W : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    {t : ℝ | PresentWithPotential identityField W (rankOnePhase j t) E}.Countable := by
  have he : rankOneIdentityTensor.field = identityField := by
    funext x i l
    exact rankOneIdentity_entry x i l
  simpa only [he] using rankOneIdentity_phase_countable j W E

private theorem rankOne_mFourier_smooth (n : Index) :
    ContDiff ℝ ∞ (fun y : Phase => mFourier n (torusProjection y)) := by
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro j _
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).div_const _)

/-- Literal finite Fourier fields have smooth periodic lifts coordinatewise. -/
theorem TrigTensor.entry_smooth_lift (A : TrigTensor) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y : Phase => A.field (torusProjection y) i j) := by
  unfold TrigTensor.field
  refine contDiff_const.add (ContDiff.sum fun g _ => contDiff_const.mul ?_)
  exact Complex.reCLM.contDiff.comp (contDiff_const.mul (rankOne_mFourier_smooth g))

/-- For a fixed energy the active rank-one pencil has at most countably
many real phases. The positive stiffness is the actual finite Fourier entry
of the original tensor. No smoothness of the bounded mass and potential
operators is needed beyond their exact reduction of the active subspace. -/
theorem TrigTensor.rankOne_active_phase_countable {A : TrigTensor} {j : Fin 3}
    (hA : A.PassiveSolenoidalData (passiveExcept j)) (hpos : ∀ x, 0 < A.field x j j)
    (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 (passiveExcept j) (W f) = W (passiveMeanL2 (passiveExcept j) f))
    (hM : ∀ f, passiveMeanL2 (passiveExcept j) (M f) = M (passiveMeanL2 (passiveExcept j) f)) :
    {t : ℝ | PresentOnPassiveMean A.field W M (passiveExcept j) (rankOnePhase j t) E}.Countable := by
  let B := A.scalarActiveTensor j
  let C := rankOneIdentityTensor
  let f (x : Cell) := Real.sqrt (A.field x j j)
  have hf : ContDiff ℝ ∞ (f ∘ torusProjection) :=
    (A.entry_smooth_lift j j).sqrt (fun y => (hpos (torusProjection y)).ne')
  have hz : SmoothPeriodicScalar (fun x => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  have hfc : Continuous f := (A.field_continuous j j).sqrt
  have hfpos (x : Cell) : 0 < f x := Real.sqrt_pos.mpr (hpos x)
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hfloor : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x :=
    Eventually.of_forall fun x => hmin (mem_univ x)
  have hs (x : Cell) (i l : Fin 3) : B.field x i l = C.field x i l * f x ^ 2 := by
    change (A.scalarActiveTensor j).field x i l = rankOneIdentityTensor.field x i l * f x ^ 2
    rw [A.scalarActiveTensor_field,rankOneIdentity_entry]
    by_cases h : i = l <;> simp [h,f,Real.sq_sqrt (hpos x).le]
  have hC (i l : Fin 3) : SmoothPeriodicScalar (fun x => (C.field x i l : ℂ)) := by
    change ContDiff ℝ ∞ (fun y : Phase => (rankOneIdentityTensor.field (torusProjection y) i l : ℂ))
    simp only [rankOneIdentity_entry]
    exact contDiff_const
  obtain ⟨Q,hQ⟩ := variableScalar_exists_potential_of_flux B.field C.field B.boundedField C.boundedField
    C.field_symmetric f hz (hfpos x₀) hfloor hs (scalarPhysicalFlux C.field f)
    (smooth_scalarPhysicalFlux C.field f hC hz) (fun _ => EventuallyEq.rfl) (W-(E : ℂ) • M) 0
  apply (rankOneIdentity_phase_countable j Q 0).mono
  intro t ht
  have hB := A.present_scalarActiveTensor_of_presentOnPassiveMean hA t E W M hW hM ht
  exact (hQ (rankOnePhase j t)).mp ((presentWithPotentialAndMass_iff B.field W M _ E).mp hB)

/-- In rank one each nonempty real phase interval supplies an omission in
the active restriction, at every prescribed energy. -/
theorem TrigTensor.rankOne_active_omitted_in_open {A : TrigTensor} {j : Fin 3}
    (hA : A.PassiveSolenoidalData (passiveExcept j)) (hpos : ∀ x, 0 < A.field x j j)
    (W M : CellL2 →L[ℂ] CellL2) (E : ℝ)
    (hW : ∀ f, passiveMeanL2 (passiveExcept j) (W f) = W (passiveMeanL2 (passiveExcept j) f))
    (hM : ∀ f, passiveMeanL2 (passiveExcept j) (M f) = M (passiveMeanL2 (passiveExcept j) f))
    (J : Set ℝ) (hJ : IsOpen J) (hn : J.Nonempty) :
    ∃ t ∈ J, ¬ PresentOnPassiveMean A.field W M (passiveExcept j) (rankOnePhase j t) E := by
  have hd := (A.rankOne_active_phase_countable hA hpos W M E hW hM).dense_compl ℝ
  obtain ⟨t,ht,homit⟩ := dense_iff_inter_open.mp hd J hJ hn
  exact ⟨t,ht,homit⟩

end PeriodicAcoustic
