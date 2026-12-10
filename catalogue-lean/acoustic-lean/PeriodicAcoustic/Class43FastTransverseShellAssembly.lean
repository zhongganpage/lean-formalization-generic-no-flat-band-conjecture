import PeriodicAcoustic.Class43AxialDemodulation
import PeriodicAcoustic.Class43FastTransverseWoundShell

/-! Finite omitted axial matrices have small physical shell compressions
on a quadratic energy window in the unlinked stationary geometry. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class43

open Class35 Class37 Class38 Class39 Class41

attribute [local instance] circleHaarMeasureSpace

private theorem axialDemodulation_smooth (j : ℤ) :
    SmoothPeriodicScalar (mFourier (-axialSectorCharacter j)) := by
  change ContDiff ℝ ∞ (fun x : Phase => mFourier (-axialSectorCharacter j) (torusProjection x))
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro i _
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i))).div_const _)

private theorem paddedRowShell_selfAdjoint
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (p : ℝ) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField (fun _ => p) G 0) a)
    (b : TransversePhase) (E L : ℝ) (r : ℤ) :
    let P := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L r).starProjection
    P.adjoint = P := by
  dsimp only
  exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    (fun u v =>
      (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L r).starProjection_isSymmetric u v)).symm

private theorem exists_quadraticWindow_axialSliceShell_norm_le
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hG₀ : ∀ y (v : TransversePhase), 0 ≤ ∑ i, ∑ j, G y i j*(v i*v j))
    {a L ε : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hε : 0 < ε)
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, Continuous (d N))
    (hWind : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    (lags : Finset ℤ) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ j ∈ lags, ∀ E ∈ Icc 0 (η*(N:ℝ)^2),
      ∀ (p : ℝ) (_hp : 0 ≤ p) (hell : RealElliptic (stationaryField (fun _ => p) G 0) a)
        (_hhi : E+L < p*(2*Real.pi)^2) (b : TransversePhase) (r m : ℤ),
      let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
      ‖(P r).comp ((continuousScalarL2Mul (axialSliceLiftedSymbol (d N) (hd N) j)).comp (P m))‖ ≤ ε := by
  have hSingle (j : ℤ) :=
    exists_quadraticWindow_woundTransverse_compression_le G hG hGsym ha hL hε β hβ
      hMean d hd hWind _ (axialDemodulation_smooth j)
  choose θ hθpos hθ using hSingle
  let S := insert 0 lags
  have hS : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let η := S.inf' hS θ
  have hη : 0 < η := (Finset.lt_inf'_iff hS).mpr (fun j _ => hθpos j)
  have hηθ (j : ℤ) (hj : j ∈ lags) : η ≤ θ j :=
    Finset.inf'_le θ (Finset.mem_insert_of_mem hj)
  have hEv : ∀ᶠ N : ℕ in atTop, ∀ j ∈ lags, ∀ E ∈ Icc 0 (θ j*(N:ℝ)^2),
      ∀ (p : ℝ) (hell : RealElliptic (stationaryField (fun _ => p) G 0) a)
        (b : TransversePhase) (r m : ℤ),
      let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
      ‖(P r).comp
        ((continuousScalarL2Mul ⟨fun x => mFourier (-axialSectorCharacter j) x*(d N x : ℂ),
          (axialDemodulation_smooth j).continuous.mul (Complex.continuous_ofReal.comp (hd N))⟩).comp (P m))‖ ≤ ε :=
    (Filter.eventually_all_finset lags).mpr fun j _ => hθ j
  refine ⟨η,hη,?_⟩
  filter_upwards [hEv] with N hN
  intro j hj E hE p hp hell hhi b r m
  dsimp only
  let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
  have hZero (i : ℤ) (x : CellL2) : axialL2Projection 0 (P i x) = P i x :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hp ha hell b 0 hhi i
      (Submodule.starProjection_apply_mem _ x)
  have hAdj : (P r).adjoint = P r := paddedRowShell_selfAdjoint G hG hGsym p ha hell b E L r
  change ‖(P r).comp ((continuousScalarL2Mul (axialSliceLiftedSymbol (d N) (hd N) j)).comp (P m))‖ ≤ ε
  rw [axialSliceLiftedSymbol_sandwich_eq_demodulated (d N) (hd N) j (P r) (P m)
      (by rw [hAdj]; exact hZero r) (hZero m),
    ← ContinuousLinearMap.comp_assoc (characterL2Mul (-axialSectorCharacter j)),
    axialProfileMultiplier_demodulated_eq_symbol]
  exact hN j hj E ⟨hE.1, hE.2.trans (mul_le_mul_of_nonneg_right (hηθ j hj) (sq_nonneg _))⟩
    p hell b r m

set_option maxHeartbeats 1000000 in
private theorem layeredOmittedEntryMultiplier_eq_slices (M : ℕ) (s : ℂ)
    (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U) (r m : ℤ) :
    layeredOmittedEntryMultiplier M s d U hd hU r m =
      if IsOmittedAxialPair M r m then
        (class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) •
          continuousScalarL2Mul (axialSliceLiftedSymbol d hd (r-m)) +
          continuousScalarL2Mul (axialSliceLiftedSymbol U hU (r-m))
      else 0 := by
  classical
  unfold layeredOmittedEntryMultiplier omittedShellMatrixEnvelope
  split_ifs
  · change continuousScalarL2Mul ((class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m) •
      axialSliceLiftedSymbol d hd (r-m) +
      axialSliceLiftedSymbol U hU (r-m)) = _
    rw [map_add, map_smul]
  · change continuousScalarL2Mul (0 : C(Cell,ℂ)) = 0
    exact map_zero _

/-- Padding can be chosen above a prescribed finite energy window at
the same ellipticity floor as any unit-padded stationary field. -/
theorem exists_stationaryPadding_above_shell
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) {a : ℝ}
    (hBase : RealElliptic (stationaryField (fun _ => 1) G 0) a) (E L : ℝ) :
    ∃ p ≥ (0:ℝ), ∃ _ : RealElliptic (stationaryField (fun _ => p) G 0) a,
      E+L < p*(2*Real.pi)^2 := by
  let c : ℝ := (2*Real.pi)^2
  have hc : 0 < c := by dsimp only [c]; positivity
  let p : ℝ := max 1 ((E+L+1)/c)
  have hp : 1 ≤ p := le_max_left _ _
  have hI : (E+L+1)/c ≤ p := le_max_right _ _
  have hEq : stationaryField (fun _ => p) G 0 =
      fun x i j => stationaryField (fun _ => 1) G 0 x i j + (p-1)*axialStiffnessField 0 x i j := by
    funext x i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [stationaryField,axialStiffnessField,hi,hj]
    ring
  have hell : RealElliptic (stationaryField (fun _ => p) G 0) a := by
    rw [hEq]
    exact axial_add_nonneg_elliptic _ hBase 0 (sub_nonneg.mpr hp)
  exact ⟨p, zero_le_one.trans hp, hell, by linarith only [(div_le_iff₀ hc).mp hI]⟩

/-- For two zero-fast-mean profiles, the exact finite omitted matrix has
small physical shell compression throughout a quadratic energy window.
The coefficient of that window is chosen after the finite-shell tolerance. -/
theorem exists_quadraticWindow_finiteOmittedAxialMatrix_compression_le
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    {a : ℝ} (ha : 0 < a)
    (hBase : RealElliptic (stationaryField (fun _ => 1) G 0) a)
    (M : ℕ) (rows : Finset ℤ) (s : ℂ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (β V : TransverseFastCell → ℝ) (hβ : Continuous β) (hV : Continuous V)
    (hMeanβ : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (hMeanV : ∀ x : Cell, (∫ u : TransverseCell, V (transverseFastPoint x u)) = 0)
    (d U : ℕ → Cell → ℝ) (hd : ∀ N, Continuous (d N)) (hU : ∀ N, Continuous (U N))
    (hdW : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    (hUW : ∀ N x, U N x = V (transverseFastPoint x (N • transversePoint x))) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ E ∈ Icc 0 (η*(N:ℝ)^2),
      ∃ (b : TransversePhase) (p : ℝ)
        (hell : RealElliptic (stationaryField (fun _ => p) G 0) a),
      let χ := finitePaddedShellProjection rows
        (fun r => (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L r).starProjection)
      let K := finiteOmittedAxialMatrix M rows
        (class39OmittedBlocks s (axialProfileMultiplier (d N) (hd N)) (axialProfileMultiplier (U N) (hU N)))
      ‖χ.comp (K.comp χ)‖ ≤ δ := by
  have hG₀ (y : TransverseCell) (v : TransversePhase) :
      0 ≤ ∑ i, ∑ j, G y i j*(v i*v j) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hGpos y v hv).le
  let J (r m : ℤ) := ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖
  let X := ∑ r ∈ rows, ∑ m ∈ rows, (J r m + 1)
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) zero_le_one
  let ε := δ/(X+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let lags := (rows.product rows).image (fun pair => pair.1 - pair.2)
  obtain ⟨ηd,hηd,hD⟩ := exists_quadraticWindow_axialSliceShell_norm_le G hG hGsym hG₀
    ha hL hε β hβ hMeanβ d hd hdW lags
  obtain ⟨ηU,hηU,hU'⟩ := exists_quadraticWindow_axialSliceShell_norm_le G hG hGsym hG₀
    ha hL hε V hV hMeanV U hU hUW lags
  let η := min ηd ηU
  refine ⟨η, lt_min hηd hηU, ?_⟩
  filter_upwards [hD,hU'] with N hD hU'
  intro E hE
  obtain ⟨p,hp,hell,hhi⟩ := exists_stationaryPadding_above_shell G hBase E L
  let b : TransversePhase := 0
  refine ⟨b,p,hell,?_⟩
  dsimp only
  let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
  have hAdj (r : ℤ) (_ : r ∈ rows) : (P r).adjoint = P r :=
    paddedRowShell_selfAdjoint G hG hGsym p ha hell b E L r
  have hZero (r : ℤ) (_ : r ∈ rows) (x : CellL2) : axialL2Projection 0 (P r x) = P r x :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ hp ha hell b 0 hhi r
      (Submodule.starProjection_apply_mem _ x)
  refine (finiteOmittedAxialMatrix_layeredShell_norm_le M rows s (d N) (U N)
    (hd N) (hU N) P hAdj hZero).trans ?_
  calc
    _ ≤ ∑ r ∈ rows, ∑ m ∈ rows, (J r m+1)*ε := by
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum
      intro m hm
      have hLag : r-m ∈ lags := by
        exact Finset.mem_image.mpr ⟨(r,m),Finset.mem_product.mpr ⟨hr,hm⟩,rfl⟩
      have hEd : E ∈ Icc 0 (ηd*(N:ℝ)^2) :=
        ⟨hE.1,hE.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩
      have hEU : E ∈ Icc 0 (ηU*(N:ℝ)^2) :=
        ⟨hE.1,hE.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))⟩
      rw [layeredOmittedEntryMultiplier_eq_slices]
      split_ifs
      · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, add_mul, one_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hU' (r-m) hLag E hEU p hp hell hhi b r m))
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hD (r-m) hLag E hEd p hp hell hhi b r m) (norm_nonneg _)
      · rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, norm_zero]
        exact mul_nonneg (add_nonneg (norm_nonneg _) zero_le_one) hε.le
    _ = X*ε := by simp only [X, Finset.sum_mul]
    _ ≤ δ := by
      have hDen : 0 < X+1 := by positivity
      dsimp only [ε]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hDen).mpr
      nlinarith only [hδ]

end PeriodicAcoustic.Class43
