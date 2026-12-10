import PeriodicAcoustic.R068ChiralCoframe
import PeriodicAcoustic.R068ClosedCoframePrimitive
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Integrating the closed dual coframe gives actual local coordinates
in which the calibrated reference kinetic symbol is constant. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Remark068

def pullbackCotangentPair (D : LocalPlane →L[ℝ] LocalPlane) (p : LocalPlane) : LocalPlane :=
  let e := D (1,0)
  let f := D (0,1)
  (p.1*e.1 + p.2*e.2, p.1*f.1 + p.2*f.2)

theorem linearMomentum_pullbackCotangentPair (V : LocalPlane → LocalPlane) (x : LocalPlane)
    (D : LocalPlane →L[ℝ] LocalPlane) (p : LocalPlane) :
    linearMomentum V (x,pullbackCotangentPair D p) =
      p.1*(D (V x)).1 + p.2*(D (V x)).2 := by
  have hD : D (V x) = (V x).1 • D (1,0) + (V x).2 • D (0,1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  unfold linearMomentum pullbackCotangentPair
  change (V x).1*(p.1*(D (1,0)).1+p.2*(D (1,0)).2) +
    (V x).2*(p.1*(D (0,1)).1+p.2*(D (0,1)).2) = _
  rw [hD]
  have hfst (r : ℝ) (v : LocalPlane) : (r • v).1 = r * v.1 := rfl
  have hsnd (r : ℝ) (v : LocalPlane) : (r • v).2 = r * v.2 := rfl
  simp only [Prod.fst_add,Prod.snd_add,hfst,hsnd]
  ring

/-- The two integrated dual components form a local chart and pull the
reference symbol into a constant positive multiple of the Euclidean one. -/
theorem closed_coframe_flat_kinetic
    (θ₁ θ₂ : LocalPlane → LocalPlane →L[ℝ] ℝ) (V W : LocalPlane → LocalPlane)
    (hθ₁ : ContDiff ℝ 1 θ₁) (hθ₂ : ContDiff ℝ 1 θ₂)
    (s : Set LocalPlane) (hOpen : IsOpen s) (hConvex : Convex ℝ s)
    (hClosed₁ : ∀ y ∈ s, ∀ u v, (fderiv ℝ θ₁ y u) v = (fderiv ℝ θ₁ y v) u)
    (hClosed₂ : ∀ y ∈ s, ∀ u v, (fderiv ℝ θ₂ y u) v = (fderiv ℝ θ₂ y v) u)
    (hDual₁ : ∀ y ∈ s, ((θ₁ y).prod (θ₂ y)) (V y) = (1,0))
    (hDual₂ : ∀ y ∈ s, ((θ₁ y).prod (θ₂ y)) (W y) = (0,1))
    (Q : LocalPhase → ℝ) {c : ℝ} (hc : 0 < c)
    (hKinetic : ∀ y ∈ s, ∀ p : LocalPlane,
      linearMomentum V (y,p)^2 + linearMomentum W (y,p)^2 = c * Q (y,p))
    {a : LocalPlane} (ha : a ∈ s)
    (hSpan : ∀ u : LocalPlane, ∃ b d : ℝ, u = b • V a + d • W a) :
    ∃ F : OpenPartialHomeomorph LocalPlane LocalPlane, a ∈ F.source ∧
      ∀ᶠ y in 𝓝 a, HasFDerivAt F ((θ₁ y).prod (θ₂ y)) y ∧
        ∀ p : LocalPlane, Q (y,pullbackCotangentPair ((θ₁ y).prod (θ₂ y)) p) =
          (p.1^2+p.2^2)/c := by
  let F (y : LocalPlane) := (radialOneFormPrimitive θ₁ a y,radialOneFormPrimitive θ₂ a y)
  let D (y : LocalPlane) := (θ₁ y).prod (θ₂ y)
  have hDeriv (y : LocalPlane) (hy : y ∈ s) : HasFDerivAt F (D y) y :=
    (radialOneFormPrimitive_hasFDerivAt θ₁ hθ₁ hConvex hClosed₁ ha hy).prodMk
      (radialOneFormPrimitive_hasFDerivAt θ₂ hθ₂ hConvex hClosed₂ ha hy)
  have hD : Continuous D := by
    have hExpr : D = fun y => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (θ₁ y) +
        (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (θ₂ y) := by
      funext y
      ext <;> simp [D]
    rw [hExpr]
    exact (continuous_const.clm_comp hθ₁.continuous).add
      (continuous_const.clm_comp hθ₂.continuous)
  have hStrict := hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.mono (hOpen.mem_nhds ha) hDeriv) hD.continuousAt
  have hVal (b d : ℝ) : D a (b • V a + d • W a) = (b,d) := by
    rw [map_add,map_smul,map_smul,hDual₁ a ha,hDual₂ a ha]
    ext <;> simp
  have hInj : Function.Injective (D a) := by
    intro u v h
    obtain ⟨b,d,rfl⟩ := hSpan u
    obtain ⟨b',d',rfl⟩ := hSpan v
    rw [hVal,hVal] at h
    cases h
    rfl
  have hSurj : Function.Surjective (D a) := fun p => ⟨p.1 • V a + p.2 • W a,hVal p.1 p.2⟩
  let E := ContinuousLinearEquiv.ofBijective (D a) (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  have hInv : HasStrictFDerivAt F (E : LocalPlane →L[ℝ] LocalPlane) a := hStrict
  refine ⟨hInv.toOpenPartialHomeomorph F, hInv.mem_toOpenPartialHomeomorph_source,?_⟩
  filter_upwards [hOpen.mem_nhds ha] with y hy
  refine ⟨hDeriv y hy,fun p => ?_⟩
  have h := hKinetic y hy (pullbackCotangentPair (D y) p)
  rw [linearMomentum_pullbackCotangentPair,linearMomentum_pullbackCotangentPair,
    hDual₁ y hy,hDual₂ y hy] at h
  simp only [mul_one,mul_zero,add_zero,zero_add] at h
  exact (eq_div_iff hc.ne').mpr (by rw [mul_comm]; exact h.symm)

/-- Commuting chiral quadratics with full-rank calibrated reference
kinetic symbol give a flat chart by integrating the dual frame. -/
theorem commuting_chiral_flat_kinetic
    (θ₁ θ₂ : LocalPlane → LocalPlane →L[ℝ] ℝ) (V W : LocalPlane → LocalPlane)
    (hθ₁ : ContDiff ℝ 1 θ₁) (hθ₂ : ContDiff ℝ 1 θ₂)
    (s : Set LocalPlane) (hOpen : IsOpen s) (hConvex : Convex ℝ s)
    (hV : DifferentiableOn ℝ V s) (hW : DifferentiableOn ℝ W s)
    (hDual₁ : ∀ y ∈ s, ((θ₁ y).prod (θ₂ y)) (V y) = (1,0))
    (hDual₂ : ∀ y ∈ s, ((θ₁ y).prod (θ₂ y)) (W y) = (0,1))
    (hCommute : ∀ y ∈ s, ∀ p : LocalPlane,
      canonicalPoisson (chiralReal (linearMomentum V) (linearMomentum W))
        (chiralImag (linearMomentum V) (linearMomentum W)) (y,p) = 0)
    (Q : LocalPhase → ℝ) {c : ℝ} (hc : 0 < c)
    (hPos : ∀ y ∈ s, ∀ p : LocalPlane, p ≠ 0 → 0 < Q (y,p))
    (hKinetic : ∀ y ∈ s, ∀ p : LocalPlane,
      linearMomentum V (y,p)^2 + linearMomentum W (y,p)^2 = c * Q (y,p))
    {a : LocalPlane} (ha : a ∈ s) :
    ∃ F : OpenPartialHomeomorph LocalPlane LocalPlane, a ∈ F.source ∧
      ∀ᶠ y in 𝓝 a, HasFDerivAt F ((θ₁ y).prod (θ₂ y)) y ∧
        ∀ p : LocalPlane, Q (y,pullbackCotangentPair ((θ₁ y).prod (θ₂ y)) p) =
          (p.1^2+p.2^2)/c := by
  have hMom (y : LocalPlane) (hy : y ∈ s) (p : LocalPlane) (hp : p ≠ 0) :
      0 < linearMomentum V (y,p)^2 + linearMomentum W (y,p)^2 := by
    rw [hKinetic y hy]
    exact mul_pos hc (hPos y hy p hp)
  refine closed_coframe_flat_kinetic θ₁ θ₂ V W hθ₁ hθ₂ s hOpen hConvex ?_ ?_
    hDual₁ hDual₂ Q hc hKinetic ha (momentum_frame_spans_of_pos V W a (hMom a ha))
  · intro y hy u v
    have hN := hOpen.mem_nhds hy
    have hVPair : (fun z => θ₁ z (V z)) =ᶠ[𝓝 y] fun _ => 1 :=
      Filter.Eventually.mono hN fun z hz => congrArg Prod.fst (hDual₁ z hz)
    have hWPair : (fun z => θ₁ z (W z)) =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.Eventually.mono hN fun z hz => congrArg Prod.fst (hDual₂ z hz)
    exact calibrated_chiral_dual_closed_at (hθ₁.differentiable one_ne_zero y)
      ((hV y hy).differentiableAt hN) ((hW y hy).differentiableAt hN)
      (hMom y hy) hVPair hWPair (hCommute y hy) u v
  · intro y hy u v
    have hN := hOpen.mem_nhds hy
    have hVPair : (fun z => θ₂ z (V z)) =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.Eventually.mono hN fun z hz => congrArg Prod.snd (hDual₁ z hz)
    have hWPair : (fun z => θ₂ z (W z)) =ᶠ[𝓝 y] fun _ => 1 :=
      Filter.Eventually.mono hN fun z hz => congrArg Prod.snd (hDual₂ z hz)
    exact calibrated_chiral_dual_closed_at (hθ₂.differentiable one_ne_zero y)
      ((hV y hy).differentiableAt hN) ((hW y hy).differentiableAt hN)
      (hMom y hy) hVPair hWPair (hCommute y hy) u v

end PeriodicAcoustic.Remark068
