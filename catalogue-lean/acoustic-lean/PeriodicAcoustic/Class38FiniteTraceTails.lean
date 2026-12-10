import PeriodicAcoustic.Class38FiniteTraceProjection
import PeriodicAcoustic.Class38PaddedTraceTails

/-! The bounded row forcing gives uniform resolvent tails on a finite axial
trace. The sum uses the squared norms of orthogonal rows. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A reference value inverse supplies the weak equation in each retained
row. Different rows may use different weak solutions. -/
def HasFiniteAxialReferenceRows (J : Finset ℤ) (T : formGraph 0 →L[ℂ] formGraph 0)
    (R : CellL2 →L[ℂ] CellL2) (ρ : ℝ) : Prop :=
  ∀ (f : CellL2) (r : ℤ), r ∈ J →
    ∃ u : formGraph 0, ‖formGraphValue 0 u‖ ≤ ρ*‖f‖ ∧
      axialL2Projection r (formGraphValue 0 u) = axialL2Projection r (R f) ∧
      ∀ v : formGraph 0, axialProjection r v = v →
        inner ℂ v (T u) = inner ℂ (formGraphValue 0 v) f

/-- A common upper bound for the row coupling at all axial labels at most
`N` in absolute value, for axial degree `M` and imaginary height at most one. -/
def finiteAxialRowCap (N M : ℕ) (A : ℝ) : ℝ :=
  A*(2*Real.pi*N+1)*(2*Real.pi*(N+M)+1)

theorem finiteAxialRowCap_nonneg (N M : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ finiteAxialRowCap N M A := by
  unfold finiteAxialRowCap
  positivity

theorem finiteAxialRowCap_controls (N M : ℕ) (α : Cell → ℝ) (hα : Continuous α)
    {A : ℝ} (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A) (s : ℂ) (hs : ‖s‖ ≤ 1) :
    ‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)*(2*Real.pi*(N+M)+‖s‖) ≤ finiteAxialRowCap N M A := by
  have hA : 0 ≤ A := (norm_nonneg _).trans hαcap
  unfold finiteAxialRowCap
  gcongr

/-- Orthogonal row bounds imply a global right-tail estimate. The number of
retained rows enters through its square root. -/
theorem finiteAxialTrace_rightTail_of_row_bounds (J : Finset ℤ) (χ R : CellL2 →L[ℂ] CellL2)
    {L D : ℝ} (hL : 0 < L) (hD : 0 ≤ D)
    (hcomm : ∀ r f, axialL2Projection r (χ f) = χ (axialL2Projection r f))
    (hrow : ∀ (f : CellL2) (r : ℤ), r ∈ J →
      L*‖(1-χ) (axialL2Projection r (R f))‖ ≤ D*‖f‖) :
    ‖(1-χ).comp ((finiteAxialTrace J).comp R)‖ ≤ Real.sqrt (J.card : ℝ)*D/L := by
  let V := (1-χ).comp ((finiteAxialTrace J).comp R)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖V f‖ ≤ (Real.sqrt (J.card : ℝ)*D/L)*‖f‖
  have hv (r : ℤ) : axialL2Projection r (V f) =
      if r ∈ J then (1-χ) (axialL2Projection r (R f)) else 0 := by
    change axialL2Projection r ((1-χ) (finiteAxialTrace J (R f))) = _
    rw [sub_apply,one_apply_eq_self,map_sub,hcomm,axialL2Projection_finiteAxialTrace]
    split_ifs <;> simp
  have hsum : (∑ r ∈ J, ‖axialL2Projection r (V f)‖^2) = ‖V f‖^2 := by
    rw [← (axialL2Projection_norm_hasSum (V f)).tsum_eq]
    symm
    apply tsum_eq_sum
    intro r hr
    rw [hv,ite_eq_right hr,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hL).mpr
  rw [mul_comm ‖V f‖ L]
  apply (sq_le_sq₀ (mul_nonneg hL.le (norm_nonneg _)) (by positivity)).mp
  rw [mul_pow,← hsum,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ J, (D*‖f‖)^2 := by
      apply Finset.sum_le_sum
      intro r hr
      rw [hv,ite_eq_left hr,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hrow f r hr) 2
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,mul_pow,Real.sq_sqrt (Nat.cast_nonneg J.card)]
      ring

/-- For the conjugate-height inverse, the right-tail bound is the left-tail
bound at the original height. -/
theorem finiteAxialTrace_leftTail_of_adjoint (J : Finset ℤ) (χ R R' : CellL2 →L[ℂ] CellL2)
    (hχ : χ.adjoint = χ) (hR : R.adjoint = R') {d : ℝ}
    (h : ‖(1-χ).comp ((finiteAxialTrace J).comp R')‖ ≤ d) :
    ‖(R.comp (finiteAxialTrace J)).comp (1-χ)‖ ≤ d := by
  have he : ((R.comp (finiteAxialTrace J)).comp (1-χ)).adjoint = (1-χ).comp ((finiteAxialTrace J).comp R') := by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,map_sub,ContinuousLinearMap.adjoint_one,
      finiteAxialTrace_adjoint,hχ,hR]
  calc
    _ = ‖((R.comp (finiteAxialTrace J)).comp (1-χ)).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
    _ = _ := congrArg norm he
    _ ≤ d := h

/-- The actual padded transverse shells give the finite-trace right tail
at arbitrary fixed axial Fourier degree. -/
theorem finitePaddedShell_rightTail_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) {M N : ℕ} (hdeg : AxialProfileDegree M α)
    (J : Finset ℤ) (hJ : ∀ r ∈ J, |r| ≤ (N : ℤ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    (a : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    {A ρ L : ℝ} (hA₀ : 0 ≤ A) (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2)
    (hrows : HasFiniteAxialReferenceRows J (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)) R ρ) :
    let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
    ‖(1-finitePaddedShellProjection J Q).comp ((finiteAxialTrace J).comp R)‖ ≤
      Real.sqrt (J.card : ℝ)*(1+finiteAxialRowCap N M A*ρ)/L := by
  dsimp only
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
  let χ := finitePaddedShellProjection J Q
  let D := finiteAxialRowCap N M A
  have hD : 0 ≤ D := finiteAxialRowCap_nonneg N M hA₀
  have hcap := finiteAxialRowCap_controls N M α hα hαcap s hs
  apply finiteAxialTrace_rightTail_of_row_bounds J χ R hL (by positivity)
    (axialL2Projection_finitePaddedShellProjection_commute J Q)
  intro f r hr
  obtain ⟨u,hu,hRu,hweak⟩ := hrows f r hr
  have ht : axialTraceToZero r (formGraphValue 0 u) = axialTraceToZero r (R f) := by
    have hh := congrArg (axialTraceToZero r) hRu
    simpa only [axialTraceToZero_of_same_row] using hh
  have hv := finiteDegree_axialRow_lifted_spectralTail_le α hα G hG hGsym b c hA hB E s
    hdeg r (hJ r hr) u f hweak a ha₀ hL hell
  dsimp only at hv
  have hnorm : ‖(1-χ) (axialL2Projection r (R f))‖ ≤
      ‖(1-Q r) (axialTraceToZero r (formGraphValue 0 u))‖ := by
    rw [show χ = finitePaddedShellProjection J Q from rfl,
      finitePaddedShellProjection_complement_row J Q hr,← ht]
    exact axialTraceToZero_adjoint_norm_le _ _
  have hQ : (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r)ᗮ.starProjection =
      1-Q r := Submodule.starProjection_orthogonal _
  rw [hQ,← axialTraceToZero_eq_transverseSectorRestriction,chart_value] at hv
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm hL.le
    _ ≤ _ := hv
    _ ≤ ‖f‖+D*(ρ*‖f‖) := add_le_add le_rfl (mul_le_mul hcap hu (norm_nonneg _) hD)
    _ = _ := by ring

/-- Left and right tails for the same finite padded spectral shell, from
the weak equations at the two conjugate heights. -/
theorem finitePaddedShell_bothTails_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) {M N : ℕ} (hdeg : AxialProfileDegree M α)
    (J : Finset ℤ) (hJ : ∀ r ∈ J, |r| ≤ (N : ℤ))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    (a : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) (hell : RealElliptic (stationaryField (fun _ => a) G 0) a₀)
    {A ρ L : ℝ} (hA₀ : 0 ≤ A) (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R R' : CellL2 →L[ℂ] CellL2) (hR : R.adjoint = R')
    (hrows : HasFiniteAxialReferenceRows J (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)) R ρ)
    (hrows' : HasFiniteAxialReferenceRows J (complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) (conj s))) R' ρ) :
    let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
    let χ := finitePaddedShellProjection J Q
    let d := Real.sqrt (J.card : ℝ)*(1+finiteAxialRowCap N M A*ρ)/L
    ‖(1-χ).comp ((finiteAxialTrace J).comp R)‖ ≤ d ∧
    ‖(R.comp (finiteAxialTrace J)).comp (1-χ)‖ ≤ d := by
  dsimp only
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym a ha₀ hell b c E L r).starProjection
  refine ⟨finitePaddedShell_rightTail_opNorm_le α hα hdeg J hJ G hG hGsym b c hA hB E s hs
    a ha₀ hell hA₀ hαcap hρ hL R hrows,?_⟩
  refine finiteAxialTrace_leftTail_of_adjoint J (finitePaddedShellProjection J Q) R R'
    (finitePaddedShellProjection_adjoint J Q (fun r _ => isSelfAdjoint_starProjection _)) hR ?_
  exact finitePaddedShell_rightTail_opNorm_le α hα hdeg J hJ G hG hGsym b c hA hB E (conj s)
    (by simpa only [Complex.norm_conj] using hs) a ha₀ hell hA₀ hαcap hρ hL R' hrows'

end PeriodicAcoustic.Class38
