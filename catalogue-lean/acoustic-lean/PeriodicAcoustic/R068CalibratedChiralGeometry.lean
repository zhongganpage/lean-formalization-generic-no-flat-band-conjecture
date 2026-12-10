import PeriodicAcoustic.R068SmoothChiralFrame

/-! The exact calibrated two-dimensional symbol, without an assumed
linear frame, gives local flat coordinates in either chiral alternative. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Remark068

def coframeQuadratic (E F : LocalPlane → LocalPlane)
    (A B D : LocalPlane → ℂ) (q : LocalPhase) : ℂ :=
  quadraticSymbol (A q.1) (B q.1) (D q.1) (linearMomentum E q) (linearMomentum F q)

private theorem quadraticSymbol_eq_chiral (B : ℂ) (σ u v : ℝ) (hσ : σ^2 = 1) :
    quadraticSymbol 0 B ((σ : ℂ)*Complex.I*B) u v =
      B*((u : ℂ)+(σ : ℂ)*(v : ℂ)*Complex.I)^2 := by
  have hσ' : (σ : ℂ)^2 = 1 := by exact_mod_cast hσ
  simp only [quadraticSymbol,mul_zero,zero_add,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination
    -B*((v : ℂ)^2*Complex.I^2)*hσ' - B*(v : ℂ)^2*Complex.I_sq

private theorem coframe_chiral_flat_of_germ
    (E F : LocalPlane → LocalPlane) (hE : ContDiff ℝ 1 E) (hF : ContDiff ℝ 1 F)
    (A B D : LocalPlane → ℂ) (hB : ContDiff ℝ 1 B) (a : LocalPlane)
    (hNe : B a ≠ 0) {c : ℝ} (hc : 0 < c)
    (σ : ℝ) (hσ : σ^2 = 1)
    (hGerm : ∀ᶠ y in 𝓝 a, A y = 0 ∧ ‖B y‖ = c ∧ D y = (σ : ℂ)*Complex.I*B y)
    (hPos : ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane, p ≠ 0 → 0 < kineticSymbol E F (y,p))
    (hCommute : ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane,
      canonicalPoisson (fun q => (coframeQuadratic E F A B D q).re)
        (fun q => (coframeQuadratic E F A B D q).im) (y,p) = 0) :
    ∃ Ψ : OpenPartialHomeomorph LocalPlane LocalPlane, a ∈ Ψ.source ∧
      ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane,
        kineticSymbol E F (y,pullbackCotangentPair (fderiv ℝ Ψ y) p) = (p.1^2+p.2^2)/c := by
  obtain ⟨V,W,hV,hW,hFrame⟩ := exists_smooth_chiral_momentum_frame_near E F hE hF B hB a hNe σ hσ
  have hTogether := (hFrame.and hGerm).and (hPos.and hCommute)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hTogether
  let S : Set LocalPlane := Metric.ball a r
  have hOpen : IsOpen S := Metric.isOpen_ball
  have ha : a ∈ S := Metric.mem_ball_self hr
  have hEq (x : LocalPlane) (hx : x ∈ S) (p : LocalPlane) :
      coframeQuadratic E F A B D (x,p) = (complexMomentumPair V W (x,p))^2 := by
    have h := hBall hx
    rw [show coframeQuadratic E F A B D (x,p) = quadraticSymbol (A x) (B x) (D x)
      (linearMomentum E (x,p)) (linearMomentum F (x,p)) from rfl,h.1.2.1,h.1.2.2.2,
      quadraticSymbol_eq_chiral _ σ _ _ hσ,(h.1.1 p).1]
  have hPairCommute (y : LocalPlane) (hy : y ∈ S) (p : LocalPlane) :
      canonicalPoisson (chiralReal (linearMomentum V) (linearMomentum W))
        (chiralImag (linearMomentum V) (linearMomentum W)) (y,p) = 0 := by
    have hN : ∀ᶠ q : LocalPhase in 𝓝 (y,p), q.1 ∈ S :=
      continuous_fst.continuousAt (hOpen.mem_nhds hy)
    have hR : (fun q => (coframeQuadratic E F A B D q).re) =ᶠ[𝓝 (y,p)]
        chiralReal (linearMomentum V) (linearMomentum W) := by
      filter_upwards [hN] with q hq
      obtain ⟨x,z⟩ := q
      rw [hEq x hq z,complexMomentumPair_square]
      simp
    have hI : (fun q => (coframeQuadratic E F A B D q).im) =ᶠ[𝓝 (y,p)]
        chiralImag (linearMomentum V) (linearMomentum W) := by
      filter_upwards [hN] with q hq
      obtain ⟨x,z⟩ := q
      rw [hEq x hq z,complexMomentumPair_square]
      simp
    have h := (hBall hy).2.2 p
    unfold canonicalPoisson at h ⊢
    rw [hR.fderiv_eq (𝕜 := ℝ),hI.fderiv_eq (𝕜 := ℝ)] at h
    exact h
  refine smoothly_calibrated_chiral_flat_kinetic V W hV hW S hOpen hPairCommute
    (kineticSymbol E F) hc (fun y hy => (hBall hy).2.1) ?_ ha
  intro y hy p
  have h := hBall hy
  rw [← kineticSymbol,(h.1.1 p).2,h.1.2.2.1]

/-- A smoothly calibrated non-scalar two-dimensional form, whose two
real components commute, has a locally constant reference kinetic symbol.
The smooth linear momenta and the local coordinates are constructed. -/
theorem calibrated_chiral_flat_in_local_coordinates
    (E F : LocalPlane → LocalPlane) (hE : ContDiff ℝ 1 E) (hF : ContDiff ℝ 1 F)
    (A B D : LocalPlane → ℂ) (a : LocalPlane)
    (hA : ContinuousAt A a) (hB : ContDiff ℝ 1 B) (hD : ContinuousAt D a)
    (hNonScalar : B a ≠ 0) {c : ℝ} (hc : 0 < c)
    (hCal : ∀ᶠ x in 𝓝 a, ∀ u v : ℝ,
      ‖quadraticSymbol (A x) (B x) (D x) u v‖^2 = c^2*(u^2+v^2)^2)
    (hPos : ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane, p ≠ 0 → 0 < kineticSymbol E F (y,p))
    (hCommute : ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane,
      canonicalPoisson (fun q => (coframeQuadratic E F A B D q).re)
        (fun q => (coframeQuadratic E F A B D q).im) (y,p) = 0) :
    ∃ Ψ : OpenPartialHomeomorph LocalPlane LocalPlane, a ∈ Ψ.source ∧
      ∀ᶠ y in 𝓝 a, ∀ p : LocalPlane,
        kineticSymbol E F (y,pullbackCotangentPair (fderiv ℝ Ψ y) p) = (p.1^2+p.2^2)/c := by
  rcases quadratic_calibration_type_locally_constant A B D a hA hB.continuous.continuousAt hD
    c hc hCal with hScalar | hPlus | hMinus
  · exact False.elim (hNonScalar hScalar.self_of_nhds.2.1)
  · refine coframe_chiral_flat_of_germ E F hE hF A B D hB a hNonScalar hc
      1 (by norm_num) ?_ hPos hCommute
    simpa only [Complex.ofReal_one,one_mul] using hPlus
  · refine coframe_chiral_flat_of_germ E F hE hF A B D hB a hNonScalar hc
      (-1) (by norm_num) ?_ hPos hCommute
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using hMinus

end PeriodicAcoustic.Remark068
