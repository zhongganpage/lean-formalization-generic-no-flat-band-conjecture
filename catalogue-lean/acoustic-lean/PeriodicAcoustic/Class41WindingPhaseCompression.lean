import PeriodicAcoustic.Class41WindingShellCompression
import PeriodicAcoustic.Class41LayeredShiftClearance

/-! A uniform phase choice clearing the dangerous winding channels
yields arbitrarily small physical shell compressions for zero-mean
winding profiles. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private def verticalWindingRatio (B : UnitAddCircle → ℝ) (j : ℤ) (x : Cell) : ℂ :=
  verticalWindingHarmonic j x / (B (x 2) : ℂ)

private theorem verticalWindingRatio_smooth (B : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle))) (hB : ∀ z, 0 < B z) (j : ℤ) :
    SmoothPeriodicScalar (verticalWindingRatio B j) := by
  change ContDiff ℝ ∞ (fun y : Phase =>
    verticalWindingHarmonic j (torusProjection y) / (B (y 2 : UnitAddCircle) : ℂ))
  have he : ContDiff ℝ ∞ (fun y : Phase => verticalWindingHarmonic j (torusProjection y)) :=
    verticalWindingHarmonic_smooth j
  have hB' : ContDiff ℝ ∞ (fun y : Phase => B (y 2 : UnitAddCircle)) :=
    hBs.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
  have hinv : ContDiff ℝ ∞ (fun y : Phase => (B (y 2 : UnitAddCircle))⁻¹) := by
    have hh := (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase => (1:ℝ))).div hB'
      (fun y : Phase => (hB (y 2 : UnitAddCircle)).ne')
    change ContDiff ℝ ∞ (fun y : Phase => 1 / B (y 2 : UnitAddCircle)) at hh
    simpa only [one_div] using hh
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact he.mul (Complex.ofRealCLM.contDiff.comp hinv)

private theorem compactNormCap {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] (f : X → V) (hf : Continuous f) :
    ∃ M ≥ (0:ℝ), ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hf.norm.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  exact (hM (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)

private theorem exists_verticalWindingRatio_uniform_caps (B : UnitAddCircle → ℝ)
    (hBs : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle))) (hB : ∀ z, 0 < B z)
    (R : Finset (Fin 4 → ℤ)) :
    ∃ H ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ n ∈ R, ∀ x : Cell,
      ‖verticalWindingRatio B (n 3) x‖ ≤ H ∧
        ‖scalarMomentum 2 (verticalWindingRatio B (n 3)) x‖ ≤ C := by
  let v (n : Fin 4 → ℤ) := verticalWindingRatio B (n 3)
  let hV (n : Fin 4 → ℤ) := verticalWindingRatio_smooth B hBs hB (n 3)
  let A (x : Cell) := ∑ n ∈ R, ‖v n x‖
  let B' (x : Cell) := ∑ n ∈ R, ‖scalarMomentum 2 (v n) x‖
  have hA : Continuous A := continuous_finsetSum _ fun n _ => (hV n).continuous.norm
  have hB' : Continuous B' := continuous_finsetSum _ fun n _ =>
    (smooth_scalarMomentum (hV n) 2).continuous.norm
  obtain ⟨H, hH₀, hH⟩ := compactNormCap A hA
  obtain ⟨C, hC₀, hC⟩ := compactNormCap B' hB'
  refine ⟨H, hH₀, C, hC₀, fun n hn x => ⟨?_, ?_⟩⟩
  · exact (Finset.single_le_sum (f := fun n => ‖v n x‖)
      (fun i _ => norm_nonneg (v i x)) hn).trans ((Real.le_norm_self _).trans (hH x))
  · exact (Finset.single_le_sum (f := fun n => ‖scalarMomentum 2 (v n) x‖)
      (fun i _ => norm_nonneg (scalarMomentum 2 (v i) x)) hn).trans
        ((Real.le_norm_self _).trans (hC x))

/-- All energy-dependent padding and phase selection enter through the
vanishing of dangerous channels at one common phase. The coefficient
approximation and the shift bound use constants independent of energy
and winding degree. -/
theorem eventually_exists_layeredWindingShellCompression_le
    (B F : UnitAddCircle → ℝ) (hBs : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hB : ∀ z, 0 < B z) (hF : Continuous F)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (M : ℕ) (rows : Finset ℤ) (s : ℂ) {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ)
    (β V : UnitAddTorus (Fin 4) → ℝ) (hβ : Continuous β) (hV : Continuous V)
    (hMeanβ : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    (hMeanV : ∀ x : Cell, (∫ u : UnitAddCircle, V (fastCirclePoint x u)) = 0)
    (d U : ℕ → Cell → ℝ) (hd : ∀ N, Continuous (d N)) (hU : ∀ N, Continuous (U N))
    (hdW : ∀ N x, d N x = β (fastCirclePoint x (N • x 1)))
    (hUW : ∀ N x, U N x = V (fastCirclePoint x (N • x 1)))
    (I : ℕ → Set ℝ) (hI : ∀ N, I N ⊆ Ici 0)
    (hPhase : ∀ R : Finset (Fin 4 → ℤ), (∀ n ∈ R, n 0 ≠ 0) → ∀ D > (0:ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ E ∈ I N, ∃ (b : TransversePhase) (p : ℝ),
        0 ≤ p ∧ ∃ hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀,
          E+L < p*(2*Real.pi)^2 ∧ ∀ n ∈ R, ∀ m : ℤ,
            |b 0+2*Real.pi*(m:ℝ)+2*Real.pi*(windingCharacterIndex N n 1:ℝ)/2| ≤
                D*Real.sqrt (E+L+1)/N →
              (firstChannelL2Projection m).comp (paddedTransverseRowShell
                (layeredTransverseMatrix B 0 F) hG hGsym p ha₀ hell b 0 E L 0).starProjection = 0) :
    ∀ᶠ N : ℕ in atTop, ∀ E ∈ I N, ∃ (b : TransversePhase) (p : ℝ)
      (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀),
      let χ := finitePaddedShellProjection rows
        (fun r => (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
          hG hGsym p ha₀ hell b 0 E L r).starProjection)
      let K := finiteOmittedAxialMatrix M rows
        (class39OmittedBlocks s (axialProfileMultiplier (d N) (hd N))
          (axialProfileMultiplier (U N) (hU N)))
      ‖χ.comp (K.comp χ)‖ ≤ δ := by
  let J (r m : ℤ) := ‖class39ShiftedAxialMomentum s r * class39ShiftedAxialMomentum s m‖
  let X := ∑ r ∈ rows, ∑ m ∈ rows, (J r m + 1)
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) zero_le_one
  let ε := δ/(X+1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨S,a,hS,hApproxS⟩ := exists_uniform_winding_character_approximation β hβ hMeanβ
    (half_pos hε)
  obtain ⟨T,c,hT,hApproxT⟩ := exists_uniform_winding_character_approximation V hV hMeanV
    (half_pos hε)
  let R := S ∪ T
  have hR : ∀ n ∈ R, n 0 ≠ 0 := by
    intro n hn
    exact (Finset.mem_union.mp hn).elim (hS n) (hT n)
  let sa := ∑ n ∈ S, ‖a n‖
  let sc := ∑ n ∈ T, ‖c n‖
  let Y := sa+sc+1
  have hsa : 0 ≤ sa := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsc : 0 ≤ sc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hY : 0 < Y := by dsimp only [Y]; linarith
  let η := (ε/2)/Y
  have hη : 0 < η := div_pos (half_pos hε) hY
  have hηY : η*Y = ε/2 := div_mul_cancel₀ _ hY.ne'
  have hsaη : ε/2+η*sa ≤ ε := by
    have := mul_le_mul_of_nonneg_left (show sa ≤ Y from by dsimp only [Y]; linarith) hη.le
    linarith only [this, hηY]
  have hscη : ε/2+η*sc ≤ ε := by
    have := mul_le_mul_of_nonneg_left (show sc ≤ Y from by dsimp only [Y]; linarith) hη.le
    linarith only [this, hηY]
  obtain ⟨H,hH,C,hC,hHV⟩ := exists_verticalWindingRatio_uniform_caps B hBs hB R
  obtain ⟨Fmax,hFmax₀,hFmax⟩ := compactNormCap F hF
  have haRoot : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
  let K := 2*L*H+2*Fmax*C/Real.sqrt a₀
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let D := 1+K/(2*Real.pi*η)
  have hD₀ : 0 ≤ K/(2*Real.pi*η) := by positivity
  have hD : 0 < D := by dsimp only [D]; linarith
  have hShiftSmall : K/(2*Real.pi*D) ≤ η := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi*D)).mpr
    have hηπ : 0 < 2*Real.pi*η := by positivity
    have hh := (div_le_iff₀ hηπ).mp
      (show K/(2*Real.pi*η) ≤ D from by dsimp only [D]; linarith)
    convert hh using 1
    ring
  obtain ⟨A,hA,hwinds⟩ := eventually_linear_windingCharacterIndex_bounds R hR
  filter_upwards [hPhase R hR D hD, hwinds, eventually_ge_atTop (1:ℕ)] with N hb hw hN
  intro E hEI
  have hE : 0 ≤ E := hI N hEI
  obtain ⟨b,p,hp,hell,hpadded,hclear⟩ := hb E hEI
  refine ⟨b,p,hell,?_⟩
  dsimp only
  let Q (r : ℤ) := (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
    hG hGsym p ha₀ hell b 0 E L r).starProjection
  have hQadj (r : ℤ) (_ : r ∈ rows) : (Q r).adjoint = Q r :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      (fun u v => (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
        hG hGsym p ha₀ hell b 0 E L r).starProjection_isSymmetric u v)).symm
  have hQaxial (r : ℤ) (_ : r ∈ rows) (f : CellL2) : axialL2Projection 0 (Q r f) = Q r f :=
    paddedTransverseRowShell_axialZero_fixed _ hG hGsym hG₀ hp ha₀ hell b 0 hpadded r
      (Submodule.starProjection_apply_mem _ f)
  have hQnorm (r : ℤ) (_ : r ∈ rows) : ‖Q r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le _ u
  have hNN : 0 < (N:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN : 0 < N)
  have hsmall (r : ℤ) (_ : r ∈ rows) (m : ℤ) (_ : m ∈ rows) (n : Fin 4 → ℤ) (hn : n ∈ R) :
      ‖(Q r).comp ((characterL2Mul (windingTransverseIndex N n)).comp (Q m))‖ ≤ η := by
    let w := windingCharacterIndex N n 1
    let h := verticalWindingRatio B (n 3)
    let e := verticalWindingHarmonic (n 3)
    have hwind : Real.pi*(N:ℝ) ≤ |2*Real.pi*(w:ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      have hh := mul_le_mul_of_nonneg_left (hw n hn).1 (show 0 ≤ 2*Real.pi by positivity)
      linarith only [hh]
    have hfrac (x : Cell) : (B (x 2) : ℂ)*h x = e x := by
      dsimp only [h,e,verticalWindingRatio]
      field_simp [Complex.ofReal_ne_zero.mpr (hB (x 2)).ne']
    have hstat (i : Fin 3) (hi : i ≠ 2) (x : Cell) (t : ℝ) :
        h (x+coordinateShift i t) = h x := by
      simp [h,verticalWindingRatio,verticalWindingHarmonic,coordinateShift,Pi.single_eq_of_ne hi.symm]
    have hinv (x y : Cell) (hy : x 2 = y 2) : e x = e y :=
      congrArg (fun u : UnitAddCircle => (fourier (n 3) u : ℂ)) hy
    rw [characterL2Mul_windingTransverseIndex_eq_shift, ContinuousLinearMap.comp_assoc]
    exact (layeredShell_shift_opNorm_le_of_dangerousChannels B F hG hGsym p ha₀ hell h e
      (verticalWindingRatio_smooth B hBs hB (n 3)) (verticalWindingHarmonic_smooth (n 3))
      hfrac hstat hinv b w E hL (add_nonneg hE hL) hNN Real.pi_pos hD hwind
      (fun x => (hHV n hn x).1) (fun x => (hHV n hn x).2)
      (fun z => by simpa only [Real.norm_eq_abs] using hFmax z) (hclear n hn) r m).trans hShiftSmall
  have hCoeffD (x : Cell) :
      ‖(d N x : ℂ) - ∑ n ∈ S, a n * mFourier (windingCharacterIndex N n) x‖ ≤ ε/2 := by
    rw [hdW N x]
    exact (hApproxS N x).le
  have hCoeffU (x : Cell) :
      ‖(U N x : ℂ) - ∑ n ∈ T, c n * mFourier (windingCharacterIndex N n) x‖ ≤ ε/2 := by
    rw [hUW N x]
    exact (hApproxT N x).le
  refine (finiteOmittedAxialMatrix_layeredShell_norm_le_of_winding M N rows s (d N) (U N)
    (hd N) (hU N) S T a c hCoeffD hCoeffU Q hQadj hQaxial hQnorm hη.le hsmall).trans ?_
  calc
    _ ≤ ∑ r ∈ rows, ∑ m ∈ rows, (J r m+1)*ε := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro m _
      change J r m*(ε/2+η*sa)+(ε/2+η*sc) ≤ _
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsaη (norm_nonneg _)) hscη
    _ = X*ε := by simp only [X, Finset.sum_mul]
    _ ≤ δ := by
      have hx : 0 < X+1 := by linarith
      dsimp only [ε]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hx).mpr
      nlinarith only [hδ]

end PeriodicAcoustic.Class41