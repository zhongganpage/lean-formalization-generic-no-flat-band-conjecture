import PeriodicAcoustic.Class43FastTransverseApproximation

/-! The zero-mean profiles themselves obey the small padded-shell bound.
A fixed smooth prefactor can include an axial Fourier demodulation. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class43

open Class38
attribute [local instance] circleHaarMeasureSpace

private theorem mFourier_smooth (n : Index) : SmoothPeriodicScalar (mFourier n) := by
  change ContDiff ℝ ∞ (fun x : Phase => mFourier n (torusProjection x))
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  apply contDiff_prod
  intro j _
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).div_const _)

private theorem multiplier_comp_difference_le {P Q R S : CellL2 →L[ℂ] CellL2}
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) {δ₁ δ₂ : ℝ}
    (hR : ‖R-S‖ ≤ δ₁) (hS : ‖P.comp (S.comp Q)‖ ≤ δ₂) : ‖P.comp (R.comp Q)‖ ≤ δ₁+δ₂ := by
  have hDiff : P.comp (R.comp Q) =
      P.comp ((R-S).comp Q) + P.comp (S.comp Q) := by
    rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.add_comp, sub_add_cancel]
  rw [hDiff]
  apply norm_add_le_of_le _ hS
  calc
    _ ≤ ‖P‖*‖(R-S).comp Q‖ := P.opNorm_comp_le _
    _ ≤ ‖(R-S).comp Q‖ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hP (norm_nonneg ((R-S).comp Q))
    _ ≤ ‖R-S‖*‖Q‖ := (R-S).opNorm_comp_le _
    _ ≤ ‖R-S‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hQ (norm_nonneg (R-S))
    _ ≤ δ₁ := hR

private theorem continuousScalarL2Mul_norm_le_pointwise (f : C(Cell,ℂ)) {ε : ℝ}
    (hε : ∀ x, ‖f x‖ ≤ ε) : ‖continuousScalarL2Mul f‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hε 0))
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousScalarL2Mul_ae f u] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hε x) (norm_nonneg _)

/-- A wound zero-fast-mean profile has small projected multiplier norm
on a quadratic energy window for arbitrary stationary transverse G.
The constant is uniform in the phase and in padding at a fixed floor. -/
theorem exists_quadraticWindow_woundTransverse_compression_le
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    {a L δ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (β : TransverseFastCell → ℝ) (hβ : Continuous β)
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    (d : ℕ → Cell → ℝ) (hd : ∀ N, Continuous (d N))
    (hWind : ∀ N x, d N x = β (transverseFastPoint x (N • transversePoint x)))
    (g : Cell → ℂ) (hg : SmoothPeriodicScalar g) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ E ∈ Icc 0 (η*(N:ℝ)^2), ∀ (p : ℝ)
      (hell : RealElliptic (stationaryField (fun _ => p) G 0) a)
      (b : TransversePhase) (r m : ℤ),
      let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
      let U := continuousScalarL2Mul ⟨fun x => g x*(d N x : ℂ),
        hg.continuous.mul (Complex.continuous_ofReal.comp (hd N))⟩
      ‖(P r).comp (U.comp (P m))‖ ≤ δ := by
  let M := ‖(⟨g,hg.continuous⟩ : C(Cell,ℂ))‖
  let ε := (δ/2)/(M+1)
  have hM : 0 ≤ M := norm_nonneg _
  have hε : 0 < ε := div_pos (half_pos hδ) (by linarith)
  have hεM : M*ε ≤ δ/2 := by
    have hεeq : (M+1)*ε = δ/2 := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ (by linarith)
    exact (mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith) hε.le).trans_eq hεeq
  obtain ⟨S,c,hS,hApprox⟩ := exists_uniform_twoFastWinding_character_approximation β hβ hMean hε
  let q (n : TransverseFastIndex) : TransverseIndex := n ∘ Sum.inl
  let f (n : TransverseFastIndex) (x : Cell) := c n*(g x*mFourier (n ∘ Sum.inr) x)
  have hf (n : TransverseFastIndex) : SmoothPeriodicScalar (f n) :=
    contDiff_const.mul (hg.mul (mFourier_smooth (n ∘ Sum.inr)))
  obtain ⟨η,hη,hSmall⟩ := exists_quadraticWindow_fastTransverse_shell_compression_le G hG hGsym
    ha hL (half_pos hδ) S q hS f hf
  refine ⟨η,hη,?_⟩
  filter_upwards [hSmall] with N hN
  intro E hE p hell b r m
  dsimp only
  let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
  let D : C(Cell,ℂ) := ⟨fun x => g x*(d N x : ℂ),hg.continuous.mul (Complex.continuous_ofReal.comp (hd N))⟩
  let W (n : TransverseFastIndex) : C(Cell,ℂ) :=
    ⟨fun x => f n x*mFourier ((N : ℤ) • transverseCarrier (q n)) x,
      (hf n).continuous.mul (mFourier ((N : ℤ) • transverseCarrier (q n))).continuous⟩
  let U := ∑ n ∈ S, fastEnvelopeMultiplier (transverseCarrier (q n)) N (f n) (hf n)
  have hWU (n : TransverseFastIndex) :
      continuousScalarL2Mul (W n) = fastEnvelopeMultiplier (transverseCarrier (q n)) N (f n) (hf n) := by
    ext u : 1
    apply Lp.ext
    filter_upwards [continuousScalarL2Mul_ae (W n) u,
      smooth_character_multiplier_ae ((N : ℤ) • transverseCarrier (q n)) (f n) (hf n) u]
      with x hx hy
    exact hx.trans hy.symm
  have hDU : ‖continuousScalarL2Mul D-U‖ ≤ δ/2 := by
    have hsum : continuousScalarL2Mul (∑ n ∈ S, W n) = U := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ => hWU n
    rw [← hsum,← map_sub]
    apply continuousScalarL2Mul_norm_le_pointwise
    intro x
    have hPoint : (D-∑ n ∈ S, W n) x =
        g x*((d N x : ℂ)-∑ n ∈ S, c n *
          (mFourier ((N : ℤ) • transverseCarrier (q n)) x*mFourier (n ∘ Sum.inr) x)) := by
      simp only [D,ContinuousMap.sub_apply,ContinuousMap.coe_mk,ContinuousMap.sum_apply,mul_sub,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun n _ => by
        simp only [W,ContinuousMap.coe_mk,f]
        ring
    rw [hPoint,norm_mul,hWind N x]
    have hgx : ‖g x‖ ≤ M := (⟨g,hg.continuous⟩ : C(Cell,ℂ)).norm_coe_le_norm x
    exact (mul_le_mul hgx (hApprox N x).le (norm_nonneg _) hM).trans hεM
  have hP (i : ℤ) : ‖P i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [one_mul] using Submodule.norm_starProjection_apply_le _ x
  change ‖(P r).comp ((continuousScalarL2Mul D).comp (P m))‖ ≤ δ
  exact (multiplier_comp_difference_le (hP r) (hP m) hDU (hN E hE p hell b r m)).trans_eq (by ring)

end PeriodicAcoustic.Class43