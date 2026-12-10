import PeriodicAcoustic.Class41LayeredShellCommutator

/-! The Hilbert–Schmidt estimates for the physical channel shell
compression in Class 44. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class44

section ProjectionCompression

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Squared Hilbert–Schmidt norm of the compression from the finite
source shell to the target shell. -/
def shellHilbertSchmidtSq (S : Submodule ℂ E) (T : Submodule ℂ F)
    [FiniteDimensional ℂ S] [T.HasOrthogonalProjection] (M : E →L[ℂ] F) : ℝ :=
  ∑ i, ‖T.starProjection (M (stdOrthonormalBasis ℂ S i : E))‖^2

/-- Parseval in the target shell gives the squared matrix-entry sum in
orthonormal shell bases. -/
theorem shellHilbertSchmidtSq_eq_sum_matrix
    (S : Submodule ℂ E) (T : Submodule ℂ F)
    [FiniteDimensional ℂ S] [T.HasOrthogonalProjection] (M : E →L[ℂ] F)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ T) :
    shellHilbertSchmidtSq S T M =
      ∑ i, ∑ j, ‖inner ℂ (b j : F) (M (stdOrthonormalBasis ℂ S i : E))‖^2 := by
  apply Finset.sum_congr rfl
  intro i _
  let x := M (stdOrthonormalBasis ℂ S i : E)
  change ‖T.orthogonalProjectionOnto x‖^2 = ∑ j, ‖inner ℂ (b j : F) x‖^2
  simpa only [T.inner_orthogonalProjectionOnto_eq_of_mem_left] using
    (b.sum_sq_norm_inner_right (T.orthogonalProjectionOnto x)).symm

/-- Each source column has norm at most the compressed operator norm.
The Hilbert–Schmidt bound counts source rank alone. -/
theorem shellHilbertSchmidtSq_le_finrank_mul_norm_sq
    (S : Submodule ℂ E) (T : Submodule ℂ F)
    [FiniteDimensional ℂ S] [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (M : E →L[ℂ] F) :
    shellHilbertSchmidtSq S T M ≤
      (Module.finrank ℂ S : ℝ) * ‖T.starProjection.comp (M.comp S.starProjection)‖^2 := by
  let Q := T.starProjection.comp (M.comp S.starProjection)
  change ∑ i, ‖T.starProjection (M (stdOrthonormalBasis ℂ S i : E))‖^2 ≤
    (Module.finrank ℂ S : ℝ) * ‖Q‖^2
  calc
    _ ≤ ∑ _ : Fin (Module.finrank ℂ S), ‖Q‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hproj : S.starProjection (stdOrthonormalBasis ℂ S i : E) =
          (stdOrthonormalBasis ℂ S i : E) :=
        S.starProjection_eq_self_iff.mpr (stdOrthonormalBasis ℂ S i).property
      have hunit : ‖(stdOrthonormalBasis ℂ S i : E)‖ = 1 :=
        (stdOrthonormalBasis ℂ S).norm_eq_one i
      have h : ‖T.starProjection (M (stdOrthonormalBasis ℂ S i : E))‖ ≤ ‖Q‖ := by
        simpa only [Q, ContinuousLinearMap.comp_apply, hproj, hunit, mul_one] using
          Q.le_opNorm (stdOrthonormalBasis ℂ S i : E)
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by simp [nsmul_eq_mul]

/-- An operator between the shells is controlled by its squared
Hilbert–Schmidt norm. This turns a phase-average bound into an
operator-norm bound at a selected phase. -/
theorem shellCompression_norm_sq_le_hilbertSchmidtSq
    (S : Submodule ℂ E) (T : Submodule ℂ F)
    [FiniteDimensional ℂ S] [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (M : E →L[ℂ] F) :
    ‖T.starProjection.comp (M.comp S.starProjection)‖^2 ≤ shellHilbertSchmidtSq S T M := by
  let Q := T.starProjection.comp (M.comp S.starProjection)
  let b := stdOrthonormalBasis ℂ S
  let H := shellHilbertSchmidtSq S T M
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hop : ‖Q‖ ≤ Real.sqrt H := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    let z := S.orthogonalProjectionOnto u
    have he : S.starProjection u = ∑ i, inner ℂ (b i) z • (b i : E) := by
      change (z : E) = _
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun y : S => (y : E)) (b.sum_repr' z).symm
    have hQ : Q u = ∑ i, inner ℂ (b i) z • T.starProjection (M (b i : E)) := by
      change T.starProjection (M (S.starProjection u)) = _
      rw [he, map_sum, map_sum]
      simp only [map_smul]
    rw [hQ]
    calc
      _ ≤ ∑ i, ‖inner ℂ (b i) z • T.starProjection (M (b i : E))‖ := norm_sum_le _ _
      _ = ∑ i, ‖inner ℂ (b i) z‖ * ‖T.starProjection (M (b i : E))‖ := by
        simp only [norm_smul]
      _ ≤ Real.sqrt (∑ i, ‖inner ℂ (b i) z‖^2) * Real.sqrt H :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖z‖ * Real.sqrt H := by
        rw [b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt H * ‖u‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le u)
          (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hH)

/-- A bound on the weak matrix element of the compression yields the
same operator norm bound. -/
theorem shellCompression_opNorm_le_of_pairing
    (S : Submodule ℂ E) (T : Submodule ℂ F)
    [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (M : E →L[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hPair : ∀ u ∈ S, ∀ v ∈ T, ‖inner ℂ v (M u)‖ ≤ C * ‖v‖ * ‖u‖) :
    ‖T.starProjection.comp (M.comp S.starProjection)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro u v hu hv
  change (inner ℂ (T.starProjection (M (S.starProjection u))) v).re ≤ C
  rw [T.inner_starProjection_left_eq_right, ← RCLike.re_eq_complex_re,
    inner_re_symm, RCLike.re_eq_complex_re]
  have h := hPair (S.starProjection u) (S.starProjection_apply_mem u)
    (T.starProjection v) (T.starProjection_apply_mem v)
  have hu' := (S.norm_starProjection_apply_le u).trans_eq hu
  have hv' := (T.norm_starProjection_apply_le v).trans_eq hv
  refine (Complex.re_le_norm _).trans (h.trans ?_)
  have hv'' : C * ‖T.starProjection v‖ ≤ C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv' hC
  simpa only [mul_one] using
    mul_le_mul hv'' hu' (norm_nonneg _) hC

/-- The squared Hilbert–Schmidt bound from a weak pairing estimate. -/
theorem shellHilbertSchmidtSq_le_of_pairing
    (S : Submodule ℂ E) (T : Submodule ℂ F) [FiniteDimensional ℂ S]
    [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (M : E →L[ℂ] F) {C : ℝ} (hC : 0 ≤ C)
    (hPair : ∀ u ∈ S, ∀ v ∈ T, ‖inner ℂ v (M u)‖ ≤ C * ‖v‖ * ‖u‖) :
    shellHilbertSchmidtSq S T M ≤ (Module.finrank ℂ S : ℝ) * C^2 :=
  (shellHilbertSchmidtSq_le_finrank_mul_norm_sq S T M).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (shellCompression_opNorm_le_of_pairing S T M hC hPair) 2)
      (Nat.cast_nonneg _))

end ProjectionCompression


section PhysicalChannels

open UnitAddTorus Class38 Class41 Class43

/-- The actual real spectral shell with its first transverse Fourier
label fixed. -/
def physicalChannelShell
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ) : Submodule ℂ CellL2 :=
  realFibreSpectralShell A hA a ha hell hs k lo hi ⊓ (firstChannelL2Projection m).toLinearMap.range

instance physicalChannelShell_finiteDimensional
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ) :
    FiniteDimensional ℂ (physicalChannelShell A hA a ha hell hs k lo hi m) :=
  Submodule.finiteDimensional_of_le
    (show physicalChannelShell A hA a ha hell hs k lo hi m ≤
      realFibreSpectralShell A hA a ha hell hs k lo hi from inf_le_left)

theorem mem_physicalChannelShell_iff
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hs : ∀ x i j, A x i j = A x j i) (k : Phase) (lo hi : ℝ) (m : ℤ) (x : CellL2) :
    x ∈ physicalChannelShell A hA a ha hell hs k lo hi m ↔
      x ∈ realFibreSpectralShell A hA a ha hell hs k lo hi ∧ physicalFirstChannel m x := by
  change (x ∈ realFibreSpectralShell A hA a ha hell hs k lo hi ∧
    x ∈ (firstChannelL2Projection m).toLinearMap.range) ↔ _
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨hx, v, rfl⟩
    exact ⟨hx, (firstChannelL2Projection_eq_self_iff _ _).mp
      (firstChannelL2Projection_idempotent _ _)⟩
  · rintro ⟨hx, hchan⟩
    exact ⟨hx, x, (firstChannelL2Projection_eq_self_iff _ _).mpr hchan⟩

/-- The shell commutator controls the Hilbert–Schmidt norm of an
individual channel block away from the small denominator. At every
channel the multiplication norm gives a second bound with the same
source rank factor. -/
theorem physicalChannelShell_hilbertSchmidt_bounds
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    {k l : Phase} (hli : ∀ i : Fin 3, i ≠ 1 → l i = k i) (m q : ℤ)
    (E : ℝ) {L δ : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hδ : 0 < δ)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax) :
    let S := physicalChannelShell A hA a ha hell hAs k (E-L) (E+L) m
    let T := physicalChannelShell A hA a ha hell hAs l (E-L) (E+L) (m+q)
    let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter q))
    let Δ := (2*Real.pi*((m+q:ℤ):ℝ)+l 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2
    let K := 2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*Dmax
    (shellHilbertSchmidtSq S T M ≤ (Module.finrank ℂ S : ℝ) * ‖smoothL2Mul e he‖^2) ∧
    (δ ≤ |Δ| → shellHilbertSchmidtSq S T M ≤ (Module.finrank ℂ S : ℝ) * (K/δ)^2) := by
  dsimp only
  let S := physicalChannelShell A hA a ha hell hAs k (E-L) (E+L) m
  let T := physicalChannelShell A hA a ha hell hAs l (E-L) (E+L) (m+q)
  let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter q))
  have hH₀ : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hD₀ : 0 ≤ Dmax := (norm_nonneg _).trans (hD 0)
  have hF₀ : 0 ≤ Fmax := (norm_nonneg _).trans hF
  refine ⟨?_, fun hsep => ?_⟩
  · apply shellHilbertSchmidtSq_le_of_pairing S T M (norm_nonneg _)
    intro u _ v _
    calc
      ‖inner ℂ v (M u)‖ ≤ ‖v‖ * ‖M u‖ := norm_inner_le_norm v (M u)
      _ ≤ ‖v‖ * (‖smoothL2Mul e he‖ * ‖u‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        dsimp only [M, ContinuousLinearMap.comp_apply]
        simpa only [characterL2Mul_norm_eq] using
          (smoothL2Mul e he).le_opNorm (characterL2Mul (firstChannelCharacter q) u)
      _ = ‖smoothL2Mul e he‖ * ‖v‖ * ‖u‖ := by ring
  · let K := 2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*Dmax
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    apply shellHilbertSchmidtSq_le_of_pairing S T M (div_nonneg hK hδ.le)
    intro u hu v hv
    obtain ⟨hUs,hUc⟩ := (mem_physicalChannelShell_iff _ _ _ _ _ _ _ _ _ _ _).mp hu
    obtain ⟨hVs,hVc⟩ := (mem_physicalChannelShell_iff _ _ _ _ _ _ _ _ _ _ _).mp hv
    have hn := layeredEnvelope_shell_pairing_norm_le A hA a ha hell hAs hdiag h e hs he hfrac
      hstationary hli m q E hL hEL hUs hVs hUc hVc hH hD hF
    dsimp only at hn
    calc
      ‖inner ℂ v (M u)‖ ≤ (K * ‖v‖ * ‖u‖) / δ := (le_div_iff₀ hδ).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)).trans hn)
      _ = (K / δ) * ‖v‖ * ‖u‖ := by ring

end PhysicalChannels

end PeriodicAcoustic.Class44
