import PeriodicAcoustic.Class40IrrationalReferencePerturbation

/-! The full block reference inverse for closed slope, including the real
transverse gap on the zero row and the signed bounds on all other blocks. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem l2_eq_of_coeff {x y : CellL2}
    (h : ∀ n, mFourierCoeff x n = mFourierCoeff y n) : x = y := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem norm_sum_sq_orthogonal {ι : Type*} [Fintype ι] (x : ι → CellL2)
    (h : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) : ‖∑ i,x i‖^2 = ∑ i,‖x i‖^2 := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),sum_inner]
  simp only [inner_sum,RCLike.re_eq_complex_re,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (x i)).symm
  · intro j _ hj
    rw [h i j hj.symm,Complex.zero_re]
  · simp

private theorem reference_projection_norm_sum_sq (N : ℕ) (f : CellL2) :
    (∑ r : HalfShiftReferenceBlock N, ‖finiteReferenceL2Projection N r f‖^2) = ‖f‖^2 := by
  classical
  let P (r : HalfShiftReferenceBlock N) := finiteReferenceL2Projection N r f
  have hSupp (r : HalfShiftReferenceBlock N) : AxialL2SupportedOn {n | finiteReferenceLabel N n = r} (P r) :=
    fun n hn => by rw [finiteReferenceL2Projection_coeff,ite_eq_right (show finiteReferenceLabel N (n 0) ≠ (r:ℤ) from hn)]
  have horth (r m : HalfShiftReferenceBlock N) (h : r ≠ m) : inner ℂ (P r) (P m) = 0 :=
    inner_eq_zero_of_disjoint_axialSupport
      (Set.disjoint_left.mpr fun _ h₁ h₂ => h (Subtype.ext (h₁.symm.trans h₂))) (hSupp r) (hSupp m)
  have hsum : (∑ r, P r) = f := by
    apply l2_eq_of_coeff
    intro n
    rw [← coefficientCLM_apply,map_sum]
    simp only [coefficientCLM_apply, P, finiteReferenceL2Projection_coeff]
    let r : HalfShiftReferenceBlock N := ⟨finiteReferenceLabel N (n 0),finiteReferenceLabel_mem_all N (n 0)⟩
    rw [Finset.sum_eq_single r]
    · exact ite_eq_left rfl
    · intro m _ hm
      apply ite_eq_right
      intro he
      exact hm (Subtype.ext he.symm)
    · simp
  exact (norm_sum_sq_orthogonal P horth).symm.trans (congrArg (fun x : CellL2 => ‖x‖^2) hsum)

/-- The norm of the direct sum is bounded by the maximum of the individual
physical bounds. Orthogonal projection applies to the forcing as well as
the graph solution. -/
theorem halfShiftValueSum_norm_le_of_block_norms {N : ℕ} (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : HalfShiftReferenceBlock N, IsFiniteBlockWeakInverse N r T (S r))
    (hUnique : ∀ (r : HalfShiftReferenceBlock N) f (u : finiteBlockGraph N r),
      (∀ v : finiteBlockGraph N r, inner ℂ v.1 (T u.1) = inner ℂ (finiteBlockValue N r v) f) → u = S r f)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hNorm : ∀ r : HalfShiftReferenceBlock N, ‖(finiteBlockValue N r).comp (S r)‖ ≤ ρ) :
    ‖halfShiftValueSum S‖ ≤ ρ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hρ
  intro f
  let x (r : HalfShiftReferenceBlock N) := finiteBlockValue N r (S r f)
  have horth (r m : HalfShiftReferenceBlock N) (h : r ≠ m) : inner ℂ (x r) (x m) = 0 :=
    inner_eq_zero_of_disjoint_axialSupport
      (Set.disjoint_left.mpr fun _ h₁ h₂ => h (Subtype.ext (h₁.symm.trans h₂)))
      (finiteBlockValue_support N r (S r f)) (finiteBlockValue_support N m (S m f))
  have hr (r : HalfShiftReferenceBlock N) : ‖x r‖ ≤ ρ*‖finiteReferenceL2Projection N r f‖ := by
    have hproj : S r f = S r (finiteReferenceL2Projection N r f) := by
      apply hUnique r
      intro v
      rw [hS]
      let C : Set ℤ := {n | finiteReferenceLabel N n = r}
      have hSupp : AxialL2SupportedOn Cᶜ (f-finiteReferenceL2Projection N r f) := by
        intro n hn
        have hn' : finiteReferenceLabel N (n 0) = (r:ℤ) := by simpa only [C,mem_compl_iff,not_not,mem_ofPred_eq] using hn
        rw [← coefficientCLM_apply,map_sub,coefficientCLM_apply,coefficientCLM_apply,
          finiteReferenceL2Projection_coeff,ite_eq_left hn',sub_self]
      have hOrth := inner_eq_zero_of_disjoint_axialSupport disjoint_compl_right (finiteBlockValue_support N r v) hSupp
      rw [inner_sub_right] at hOrth
      exact sub_eq_zero.mp hOrth
    rw [show x r = finiteBlockValue N r (S r f) from rfl,hproj]
    exact (((finiteBlockValue N r).comp (S r)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hNorm r) (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp
  rw [halfShiftValueSum_apply,norm_sum_sq_orthogonal x horth,mul_pow,← reference_projection_norm_sum_sq N f,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ => by simpa only [← mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hr r) 2

set_option maxHeartbeats 980000 in
/-- At every good transverse phase the exact Class 40 reference has a
uniform physical inverse at both conjugate linked phases. The cutoff and
norm bound depend only on the lag envelope, positive floor, and chosen
transverse gap. -/
theorem exists_irrationalReferenceInverse
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hFloor : ∀ x, a ≤ α x)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j : ℝ)|^2*e j))
    (hLag : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (Vy : TransverseCell → ℝ) (hVy : Continuous Vy) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α (fun _ => C) c))
    (hB : BoundedField (stationaryField 0 (fun _ => C) c))
    {d : ℝ} (hd : 0 < d) (hell : RealElliptic (stationaryField α (fun _ => C) c) d)
    (E : ℝ) {τ g : ℝ} (hτ : 0 < τ) (hg : 0 < g)
    (hsmall : τ^2*‖axialProfileMultiplier α hα‖ ≤ g/2)
    (homit : ∀ F ∈ Icc (E-g) (E+g), ¬ TransverseSchrodingerPresent C Vy hVy b F)
    {N : ℕ} (hN : axialSameSignError N e ≤ a) :
    let T := imaginaryLinkedPencil α (fun _ => C) b c hA (fullTransversePotential Vy hVy) E τ
    let U := imaginaryLinkedPencil α (fun _ => C) b c hA (fullTransversePotential Vy hVy) E (-τ)
    let ρ := max (τ*(2*Real.pi*a))⁻¹ (g/2)⁻¹
    ∃ Y Y' : CellL2 →L[ℂ] formGraph 0,
      let R := (formGraphValue 0).comp Y
      let R' := (formGraphValue 0).comp Y'
      IsHalfShiftReferenceInverse N T T Y ∧ IsHalfShiftReferenceInverse N U U Y' ∧
      ‖R‖ ≤ ρ ∧ R.adjoint = R' ∧
      HasHalfShiftReferenceRows N T T R ρ ∧ HasHalfShiftReferenceRows N U U R' ρ := by
  dsimp only
  let G : TransverseCell → Fin 2 → Fin 2 → ℝ := fun _ => C
  let A := stationaryField α G c
  let V := fullTransversePotential Vy hVy
  let T := imaginaryLinkedPencil α G b c hA V E τ
  let U := imaginaryLinkedPencil α G b c hA V E (-τ)
  let γ := τ*(2*Real.pi*a)
  let ρ := max γ⁻¹ (g/2)⁻¹
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hρ : 0 ≤ ρ := (inv_nonneg.mpr hγ.le).trans (le_max_left _ _)
  have hAc := stationaryField_continuous α G c hα (fun _ _ => continuous_const)
  have hAs := stationaryField_symmetric α G c (fun _ => hCsym)
  have hVs := fullTransversePotential_isSelfAdjoint Vy hVy
  have hAdj (v u : formGraph 0) : inner ℂ v (T u) = star (inner ℂ u (U v)) := by
    have h := complexPencilWithPotential_conjugate_pairing A hA hAs V hVs E (imaginaryLinkedPhase b c τ) v u
    rw [imaginaryLinkedPhase_conj] at h
    exact h
  obtain ⟨dT,hdT,BT,hBT,hReT⟩ := physicalGarding_withPotential A hA hAc hAs hd hell V E (imaginaryLinkedPhase b c τ)
  obtain ⟨dU,hdU,BU,hBU,hReU⟩ := physicalGarding_withPotential A hA hAc hAs hd hell V E (imaginaryLinkedPhase b c (-τ))
  have hImT (r : HalfShiftReferenceBlock N) (hr : (r:ℤ) ≠ 0) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ finiteReferenceOrientation r*(inner ℂ u.1 (T u.1)).im :=
    imaginaryLinkedPencil_block_signedGap α hα ha hFloor e he hMoment hLag G (fun _ => hCsym) b c hA hB V hVs
      E hτ.le hN r hr u
  have hImU (r : HalfShiftReferenceBlock N) (hr : (r:ℤ) ≠ 0) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ (-finiteReferenceOrientation r)*(inner ℂ u.1 (U u.1)).im := by
    have h := congrArg Complex.im (hAdj u.1 u.1)
    change (inner ℂ u.1 (T u.1)).im = (conj (inner ℂ u.1 (U u.1))).im at h
    rw [Complex.conj_im] at h
    rw [neg_mul,← mul_neg,← h]
    exact hImT r hr u
  have hsolve (P : formGraph 0 →L[ℂ] formGraph 0) (s : ℤ → ℝ)
      (hs : ∀ r, |s r| = 1) {dp Bp : ℝ} (hdp : 0 < dp) (hBp : 0 ≤ Bp)
      (hRe : ∀ u : formGraph 0, dp*‖u‖^2 ≤ (inner ℂ u (P u)).re+Bp*‖formGraphValue 0 u‖^2)
      (hIm : ∀ (r : HalfShiftReferenceBlock N), (r:ℤ) ≠ 0 → ∀ u : finiteBlockGraph N r,
        γ*‖finiteBlockValue N r u‖^2 ≤ s r*(inner ℂ u.1 (P u.1)).im)
      (h0 : ∃ S : CellL2 →L[ℂ] finiteBlockGraph N 0,
        IsFiniteBlockWeakInverse N 0 P S ∧ ‖(finiteBlockValue N 0).comp S‖ ≤ (g/2)⁻¹ ∧
        ∀ f (u : finiteBlockGraph N 0),
          (∀ v : finiteBlockGraph N 0, inner ℂ v.1 (P u.1) = inner ℂ (finiteBlockValue N 0 v) f) → u = S f)
      (r : HalfShiftReferenceBlock N) :
      ∃ S : CellL2 →L[ℂ] finiteBlockGraph N r,
        IsFiniteBlockWeakInverse N r P S ∧ ‖(finiteBlockValue N r).comp S‖ ≤ ρ ∧
        ∀ f (u : finiteBlockGraph N r),
          (∀ v : finiteBlockGraph N r, inner ℂ v.1 (P u.1) = inner ℂ (finiteBlockValue N r v) f) → u = S f := by
    by_cases h : (r:ℤ) = 0
    · rw [h]
      obtain ⟨S,hS,hNS,hUS⟩ := h0
      exact ⟨S,hS,hNS.trans (le_max_right _ _),hUS⟩
    · obtain ⟨S,hS,hNS,hUS⟩ := exists_finiteBlockWeakInverse_signed N r P hdp hBp hγ (hs r) hRe (hIm r h)
      exact ⟨S,hS,hNS.trans (le_max_left _ _),hUS⟩
  have h0T := exists_imaginaryLinkedPencil_zeroRow_inverse C hCsym Vy hVy α hα b c hA hB E τ N hd hell hg hsmall homit
  have h0U := exists_imaginaryLinkedPencil_zeroRow_inverse C hCsym Vy hVy α hα b c hA hB E (-τ) N hd hell hg
    (by simpa only [neg_sq] using hsmall) homit
  choose S hS hNormS hUniqueS using hsolve T finiteReferenceOrientation abs_finiteReferenceOrientation hdT hBT hReT hImT h0T
  choose Q hQ hNormQ hUniqueQ using hsolve U (fun r => -finiteReferenceOrientation r)
    (fun r => (abs_neg _).trans (abs_finiteReferenceOrientation r)) hdU hBU hReU hImU h0U
  have hsT : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N T T r) (S r) := by
    simpa only [halfShiftReferenceBlockPencil_same] using hS
  have hsU : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N U U r) (Q r) := by
    simpa only [halfShiftReferenceBlockPencil_same] using hQ
  refine ⟨halfShiftGraphSum S,halfShiftGraphSum Q,halfShiftGraphSum_inverse T T S hsT ?_,
    halfShiftGraphSum_inverse U U Q hsU ?_,halfShiftValueSum_norm_le_of_block_norms T S hS hUniqueS hρ hNormS,
    halfShiftValueSum_adjoint T T U U (fun r v u => ?_) S Q hsT hsU,
    halfShiftValueSum_hasRows T T S hsT hNormS,halfShiftValueSum_hasRows U U Q hsU hNormQ⟩
  · simpa only [halfShiftReferenceBlockPencil_same] using hUniqueS
  · simpa only [halfShiftReferenceBlockPencil_same] using hUniqueQ
  · simpa only [halfShiftReferenceBlockPencil_same] using hAdj v u

end PeriodicAcoustic.Class40
