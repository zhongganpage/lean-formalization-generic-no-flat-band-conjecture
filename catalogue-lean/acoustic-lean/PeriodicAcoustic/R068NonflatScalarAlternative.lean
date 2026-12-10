import PeriodicAcoustic.R068CalibratedChiralGeometry
import Mathlib.Analysis.Convex.Topology

/-! On a connected periodic coordinate model, the calibrated
zero-versus-chiral alternative cannot vary with the base point. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Remark068

private theorem calibrated_modulus_zero_or_constant
    (A B D : LocalPlane → ℂ) (hB : Continuous B) (c : ℝ) (hc : 0 < c)
    (hCal : ∀ x u v, ‖quadraticSymbol (A x) (B x) (D x) u v‖^2 = c^2*(u^2+v^2)^2) :
    (∀ x, B x=0) ∨ (∀ x, ‖B x‖=c) := by
  have hPoss (x : LocalPlane) : ‖B x‖=0 ∨ ‖B x‖=c := by
    rcases quadratic_calibration_coefficients (A x) (B x) (D x) c hc (hCal x) with hSc | hP | hM
    · exact Or.inl (norm_eq_zero.mpr hSc.2.1)
    · exact Or.inr hP.2.1
    · exact Or.inr hM.2.1
  by_cases hZero : ∀ x, B x=0
  · exact Or.inl hZero
  · right
    push Not at hZero
    obtain ⟨x,hx⟩ := hZero
    have hxC := (hPoss x).resolve_left (norm_ne_zero_iff.mpr hx)
    let b (z : LocalPlane) := ‖B z‖
    have hRange : IsPreconnected (b '' univ) :=
      isPreconnected_univ.image b hB.norm.continuousOn
    intro y
    rcases hPoss y with hy | hy
    · have hz : (0 : ℝ) ∈ b '' univ := ⟨y,mem_univ _,hy⟩
      have ho : c ∈ b '' univ := ⟨x,mem_univ _,hxC⟩
      have hi : c/2 ∈ b '' univ := hRange.ordConnected.out hz ho ⟨by linarith,by linarith⟩
      obtain ⟨z,_,hz⟩ := hi
      rcases hPoss z with h | h
      · change ‖B z‖=c/2 at hz
        linarith
      · change ‖B z‖=c/2 at hz
        linarith
    · exact hy

/-- If the reference has a genuinely non-flat point, a calibrated commuting
rotating pair on a connected coordinate model is a constant scalar multiple
of the reference. On a torus the same test applies to the periodic lift. -/
theorem nonflat_calibrated_pair_is_constant_scalar
    (E F : LocalPlane → LocalPlane) (hE : ContDiff ℝ 1 E) (hF : ContDiff ℝ 1 F)
    (A B D : LocalPlane → ℂ) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hD : Continuous D)
    {c : ℝ} (hc : 0 < c)
    (hCal : ∀ x u v, ‖quadraticSymbol (A x) (B x) (D x) u v‖^2 = c^2*(u^2+v^2)^2)
    (hPos : ∀ x, ∀ p : LocalPlane, p ≠ 0 → 0 < kineticSymbol E F (x,p))
    (hPQ : ∀ q : LocalPhase, canonicalPoisson (fun z => (coframeQuadratic E F A B D z).re)
      (fun z => (coframeQuadratic E F A B D z).im) q = 0)
    (hRefRe : ∀ q : LocalPhase, canonicalPoisson (kineticSymbol E F)
      (fun z => (coframeQuadratic E F A B D z).re) q = 0)
    (hRefIm : ∀ q : LocalPhase, canonicalPoisson (kineticSymbol E F)
      (fun z => (coframeQuadratic E F A B D z).im) q = 0)
    (hNonFlat : ∃ x : LocalPlane,
      ¬ ∃ Ψ : OpenPartialHomeomorph LocalPlane LocalPlane, x ∈ Ψ.source ∧
        ∀ᶠ y in 𝓝 x, ∀ p : LocalPlane,
          kineticSymbol E F (y,pullbackCotangentPair (fderiv ℝ Ψ y) p) = (p.1^2+p.2^2)/c) :
    ∃ α : ℂ, ‖α‖ = c ∧ ∀ q : LocalPhase,
      coframeQuadratic E F A B D q = α*(kineticSymbol E F q : ℂ) := by
  have hB₀ : ∀ x, B x=0 := by
    rcases calibrated_modulus_zero_or_constant A B D hB.continuous c hc hCal with h | h
    · exact h
    · obtain ⟨x,hn⟩ := hNonFlat
      have hx : B x ≠ 0 := norm_ne_zero_iff.mp (by rw [h x]; exact hc.ne')
      exact False.elim (hn (calibrated_chiral_flat_in_local_coordinates E F hE hF A B D x
        hA.continuous.continuousAt hB hD.continuousAt hx hc (Eventually.of_forall hCal)
        (Eventually.of_forall hPos) (Eventually.of_forall fun y p => hPQ (y,p))))
  have hScalar (x : LocalPlane) : ‖A x‖=c ∧ D x=0 := by
    rcases quadratic_calibration_coefficients (A x) (B x) (D x) c hc (hCal x) with h | h | h
    · exact ⟨h.1,h.2.2⟩
    · rw [hB₀ x,norm_zero] at h
      exact False.elim (hc.ne' h.2.1.symm)
    · rw [hB₀ x,norm_zero] at h
      exact False.elim (hc.ne' h.2.1.symm)
  have he (q : LocalPhase) :
      coframeQuadratic E F A B D q = A q.1*(kineticSymbol E F q : ℂ) := by
    simp [coframeQuadratic,quadraticSymbol,hB₀,(hScalar q.1).2,kineticSymbol,mul_comm]
  have hRe : (fun q => (coframeQuadratic E F A B D q).re) =
      fun q => (A q.1).re*kineticSymbol E F q := by
    funext q
    simp [he,Complex.mul_re]
  have hIm : (fun q => (coframeQuadratic E F A B D q).im) =
      fun q => (A q.1).im*kineticSymbol E F q := by
    funext q
    simp [he,Complex.mul_im]
  have hCRe : ContDiff ℝ 1 (fun x => (A x).re) := Complex.reCLM.contDiff.comp hA
  have hCIm : ContDiff ℝ 1 (fun x => (A x).im) := Complex.imCLM.contDiff.comp hA
  obtain ⟨ar,har⟩ := scalar_calibrated_coefficient_constant isOpen_univ isPreconnected_univ
    (hCRe.differentiable one_ne_zero).differentiableOn (hE.differentiable one_ne_zero).differentiableOn
    (hF.differentiable one_ne_zero).differentiableOn (fun x _ => hPos x)
    (fun x _ p => by rw [← hRe]; exact hRefRe (x,p))
  obtain ⟨ai,hai⟩ := scalar_calibrated_coefficient_constant isOpen_univ isPreconnected_univ
    (hCIm.differentiable one_ne_zero).differentiableOn (hE.differentiable one_ne_zero).differentiableOn
    (hF.differentiable one_ne_zero).differentiableOn (fun x _ => hPos x)
    (fun x _ p => by rw [← hIm]; exact hRefIm (x,p))
  refine ⟨A 0,(hScalar 0).1,?_⟩
  intro q
  have hConst : A q.1=A 0 := by
    apply Complex.ext
    · exact (har q.1 (mem_univ _)).trans (har 0 (mem_univ _)).symm
    · exact (hai q.1 (mem_univ _)).trans (hai 0 (mem_univ _)).symm
  rw [he,hConst]

end PeriodicAcoustic.Remark068
