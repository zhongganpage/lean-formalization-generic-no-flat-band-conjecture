import PeriodicAcoustic.Class42LayeredSlowRowHighEnergy

/-! The same bad phase set controls the complete retained slow matrix
of the actual normalized conductivity-weighted coefficient. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class38 Class39 Class41 Class43 Class44

attribute [local instance] circleHaarMeasureSpace

private theorem rowMultiplier_eq_conductivity_mul_firstChannel
    (A : Field) (hA : BoundedField A) (B : UnitAddCircle → ℝ)
    (hEntry : ∀ x : Cell, A x 1 1 = B (x 2))
    (e : C(UnitAddCircle × UnitAddCircle,ℂ)) (γ : C(UnitAddCircle,ℂ))
    (he : ∀ X z : UnitAddCircle, e (X,z) = (B z : ℂ)*γ X) :
    continuousScalarL2Mul (rowTransverseSymbol e) =
      (fieldEntryCLM A hA 1 1).comp (firstChannelMultiplier γ) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [continuousScalarL2Mul_ae (rowTransverseSymbol e) u,
    fieldEntryCLM_ae A hA 1 1 (firstChannelMultiplier γ u),
    firstChannelMultiplier_ae γ u] with x hx hB hxγ
  change (continuousScalarL2Mul (rowTransverseSymbol e) u) x =
    (fieldEntryCLM A hA 1 1 (firstChannelMultiplier γ u)) x
  rw [hx,hB,hxγ,hEntry]
  change e (x 1,x 2) * u x = (B (x 2) : ℂ) * (γ (x 1) * u x)
  rw [he,mul_assoc]

set_option maxHeartbeats 2000000 in
/-- A single high-energy phase set of at most half the physical period
square controls the complete retained omitted slow matrix. The profile
and density correction are the actual normalized real coefficients,
each with its exact last-coordinate conductivity factor. -/
theorem exists_layeredSlowOmittedMatrix_badPhase_of_highEnergy
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    (N : ℕ) (s : ℂ) (rows : Finset ℤ)
    (d U d₀ U₀ : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hd₀ : SmoothPeriodicScalar (fun x => (d₀ x : ℂ)))
    (hU₀ : SmoothPeriodicScalar (fun x => (U₀ x : ℂ)))
    (hdEq : ∀ x : Cell, d x = B (x 2) * d₀ ![x 0,x 1,0])
    (hUEq : ∀ x : Cell, U x = B (x 2) * U₀ ![x 0,x 1,0])
    (hdMean : ∀ t : UnitAddCircle, fourierCoeff (fun X => (d₀ ![t,X,0] : ℂ)) 0 = 0)
    (hUMean : ∀ t : UnitAddCircle, fourierCoeff (fun X => (U₀ ![t,X,0] : ℂ)) 0 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ E₀ ≥ 1, ∀ E ≥ E₀, ∃ bad : Set (ℝ × ℝ), MeasurableSet bad ∧
      volume bad ≤ ENNReal.ofReal ((2*Real.pi)^2/2) ∧
      ∀ b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi), b ∉ bad →
        ∀ p ≥ 0, ∀ (a : ℝ) (ha : 0 < a)
          (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a),
        E+L < p*(2*Real.pi)^2 →
        let Q (r : ℤ) := (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
          hG hGsym p ha hell ![b.1,b.2] 0 E L r).starProjection
        let χ := finitePaddedShellProjection rows Q
        let K := finiteOmittedAxialMatrix N rows
          (class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
        ‖χ.comp (K.comp χ)‖ ≤ δ := by
  classical
  let R := ↥rows × ↥rows
  choose γ hγ h₀ hFactor using fun r : R => exists_layeredSlowOmittedPairRow_factor
    N s B d U d₀ U₀ hd hU hd₀ hU₀ hdEq hUEq hdMean hUMean r.1.val r.2.val
  let c := (rows.card:ℝ)^2
  let ε := δ/(c+1)
  have hc : 0 ≤ c := sq_nonneg _
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεc : c*ε ≤ δ := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < c+1)).mpr
    linarith only [hδ]
  obtain ⟨E₀,hE₀,hGood⟩ := exists_layeredSlowRows_badPhase_of_highEnergy F B hF hB hFs hBs
    hFlo hFbounds hBmaxPos hB0 hBmax hL hG hGsym hG₀ γ hγ h₀ hε
  refine ⟨E₀,hE₀,?_⟩
  intro E hE
  obtain ⟨bad,hbad,hArea,hRow⟩ := hGood E hE
  refine ⟨bad,hbad,hArea,?_⟩
  intro b hb hOut p hp a ha hell hPad Q χ K
  let G := layeredTransverseMatrix B 0 F
  let A := stationaryField (fun _ => p) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => p) G 0 continuous_const hG)
  have hEntry (x : Cell) : A x 1 1 = B (x 2) := by
    change paddedTransverseMatrix p (G (transversePoint x)) (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  have hQ (r : ℤ) (_ : r ∈ rows) : (Q r).adjoint = Q r :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      (fun u v => (paddedTransverseRowShell G hG hGsym p ha hell ![b.1,b.2] 0 E L r).starProjection_isSymmetric u v)).symm
  have hZero (r : ℤ) (_ : r ∈ rows) (x : CellL2) : axialL2Projection 0 (Q r x) = Q r x :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hp ha hell ![b.1,b.2] 0 hPad r
      (Submodule.starProjection_apply_mem _ x)
  have hRows (r : ℤ) (hr : r ∈ rows) (m : ℤ) (hm : m ∈ rows) :
      ‖(Q r).comp ((continuousScalarL2Mul
        (rowTransverseSymbol (layeredOmittedPairRow N s d U hd hU r m))).comp (Q m))‖ ≤ ε := by
    let k : R := (⟨r,hr⟩,⟨m,hm⟩)
    have hEq := rowMultiplier_eq_conductivity_mul_firstChannel A hA B hEntry _ (γ k) (hFactor k)
    change ‖(Q r).comp ((continuousScalarL2Mul
      (rowTransverseSymbol (layeredOmittedPairRow N s d U hd hU k.1.val k.2.val))).comp (Q m))‖ ≤ ε
    rw [hEq]
    have hQ0 (j : ℤ) : Q j = Q 0 :=
      paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell ![b.1,b.2] E L j
    rw [hQ0 r,hQ0 m]
    exact hRow b hb hOut p hp a ha hell hPad k
  exact (finiteOmittedAxialMatrix_layeredShell_norm_le_of_rowBounds N rows s d U hd hU
    Q hQ hZero ε hRows).trans hεc

end PeriodicAcoustic.Class42
