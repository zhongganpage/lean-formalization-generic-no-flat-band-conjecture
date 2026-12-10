import PeriodicAcoustic.Class38BridgeResidual
import PeriodicAcoustic.Class39ReferenceInverse
import PeriodicAcoustic.PotentialFibre
import PeriodicAcoustic.PencilInvertibility

/-! A bounded discarded tail can be absorbed after the finite shell
comparison. A complex witness excludes persistent incidence even with
a fixed bounded potential term. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class38

section ValueSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The truncated bridge uses shell estimates. Its discarded complement
only needs a small uniform operator norm. -/
theorem exists_shell_width_and_compression_for_perturbed_bridge {ρ B H₀ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hH : 0 ≤ H₀) :
    ∃ L > 0, ∃ σ > 0, ∀ (R K P χ Q : H →L[ℂ] H),
      ‖R‖ ≤ ρ → ‖K‖ ≤ B → ‖P‖ ≤ 1 → ‖χ‖ ≤ 1 →
      P.comp (K.comp P) = K → ‖χ.comp (K.comp χ)‖ ≤ σ →
      ‖(R.comp P).comp (1-χ)‖ ≤ H₀/L → ‖(1-χ).comp (P.comp R)‖ ≤ H₀/L →
      4*ρ*‖Q‖ ≤ 1/2 → ∀ x f, x+R (K x+Q x) = R f → ‖x‖ ≤ 8*ρ*‖f‖ := by
  obtain ⟨L,hL,σ,hσ,h⟩ := exists_shell_width_and_compression_for_bridge_residual (H := H) hρ hB hH
  refine ⟨L,hL,σ,hσ,fun R K P χ Q hR hK hP hχ hPK hcomp hleft hright hsmall x f he => ?_⟩
  have he' : x+R (K x) = R (f-Q x) := by
    rw [map_add,← add_assoc] at he
    rw [map_sub]
    exact eq_sub_of_add_eq he
  have hn := h R K P χ hR hK hP hχ hPK hcomp hleft hright x (f-Q x) he'
  have hx : ‖x‖ ≤ 4*ρ*‖f‖+(1/2)*‖x‖ := calc
    _ ≤ 4*ρ*‖f-Q x‖ := hn
    _ ≤ 4*ρ*(‖f‖+‖Q x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ 4*ρ*(‖f‖+‖Q‖*‖x‖) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Q.le_opNorm x)) (by positivity)
    _ = 4*ρ*‖f‖+(4*ρ*‖Q‖)*‖x‖ := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  linarith only [hx]

end ValueSpace

/-- Injectivity of the physical complex weak pencil gives a bounded
inverse. Outside a sufficiently large Fourier cube its compression is
coercive, and the remaining Schur complement is finite-dimensional. -/
theorem isUnit_complexPencilWithPotential_of_injective
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (z : Fin 3 → ℂ)
    (hz : Function.Injective (complexPencilWithPotential A hA E W z)) :
    IsUnit (complexPencilWithPotential A hA E W z) := by
  let R := ∑ i : Fin 3, ‖z i‖
  have hR (i : Fin 3) : ‖z i‖ ≤ R :=
    Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
  obtain ⟨K,hK⟩ := exists_uniform_isUnit_potential_compression A hA a ha hell W E R
  exact isUnit_graphPencil_of_injective _ (modeCube K) (hK z hR E le_rfl) hz

/-- A single injective complex fibre gives a real phase omitting the
energy, with the same bounded potential operator. -/
theorem exists_real_omission_of_complexPotential_injective
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (z : Fin 3 → ℂ)
    (hz : Function.Injective (complexPencilWithPotential A hA E W z)) :
    ∃ k : Phase, ¬ PresentWithPotential A W k E := by
  let P := {y : Fin 3 → ℂ | ∃ u : formGraph 0, u ≠ 0 ∧ complexPencilWithPotential A hA E W y u = 0}
  let g (t : ℂ) (j : Fin 3) := ((z j).re : ℂ) + t * ((z j).im : ℂ)
  have hg (t : ℂ) : AnalyticAt ℂ g t :=
    AnalyticAt.pi fun j => analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)
  have hP : HasLocalHolomorphicTests P := potential_kernel_locus_hasLocalHolomorphicTests A hA a ha hell E W
  by_contra! h
  have hr (r : ℝ) : (r : ℂ) ∈ g ⁻¹' P := by
    let k (j : Fin 3) : ℝ := (z j).re+r*(z j).im
    have hcast : g (r : ℂ) = fun j => (k j : ℂ) := by
      funext j
      simp only [g,k,Complex.ofReal_add,Complex.ofReal_mul]
    change g (r : ℂ) ∈ P
    rw [hcast]
    exact (presentWithPotential_iff_real_pencil A hA W E k).mp (h k)
  have hall := complex_line_locus_eq_univ (hP.preimage_line g hg) hr
  have hI : g Complex.I ∈ P := (Set.eq_univ_iff_forall.mp hall) Complex.I
  have heq : g Complex.I = z := by
    funext j
    simpa only [g,mul_comm Complex.I] using Complex.re_add_im (z j)
  rw [heq] at hI
  obtain ⟨u,hu,hker⟩ := hI
  exact hu (hz (hker.trans (map_zero _).symm))


/-- A kernel state of the full weak pencil solves the exact bounded
perturbation equation after applying the reference inverse. -/
theorem weakKernel_value_add_referenceCrossing_eq_zero
    {N : ℕ} {Tout Tin T : formGraph 0 →L[ℂ] formGraph 0}
    {Y : CellL2 →L[ℂ] formGraph 0} (hY : IsHalfShiftReferenceInverse N Tout Tin Y)
    (K Q : CellL2 →L[ℂ] CellL2)
    (hT : ∀ v u : formGraph 0,
      inner ℂ v (T u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
        inner ℂ (formGraphValue 0 v) (K (formGraphValue 0 u) + Q (formGraphValue 0 u)))
    (u : formGraph 0) (hu : T u = 0) :
    let x := formGraphValue 0 u
    let R := (formGraphValue 0).comp Y
    x+R (K x+Q x) = R 0 := by
  dsimp only
  let V := formGraphValue 0
  let f := K (V u)+Q (V u)
  have hy : u = Y (-f) := hY.unique (-f) u (by
    intro v
    rw [inner_neg_right]
    have h := hT v u
    rw [hu,inner_zero_right] at h
    exact eq_neg_of_add_eq_zero_left h.symm)
  have hx : V u = -V (Y f) := by rw [hy,map_neg,map_neg]
  change V u+V (Y f) = (V.comp Y) 0
  rw [hx,neg_add_cancel,map_zero]

/-- Once the actual weak identity and the two shell tail bounds are known,
the bounded bridge proves injectivity on the physical form graph. -/
theorem exists_shell_threshold_for_halfShiftReference_injective {ρ B H₀ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hH : 0 ≤ H₀) :
    ∃ L > 0, ∃ σ > 0, ∀ {N : ℕ} {Tout Tin T : formGraph 0 →L[ℂ] formGraph 0}
      {Y : CellL2 →L[ℂ] formGraph 0}, IsHalfShiftReferenceInverse N Tout Tin Y →
      ∀ (K P χ Q : CellL2 →L[ℂ] CellL2),
      let R := (formGraphValue 0).comp Y
      ‖R‖ ≤ ρ → ‖K‖ ≤ B → ‖P‖ ≤ 1 → ‖χ‖ ≤ 1 →
      P.comp (K.comp P) = K → ‖χ.comp (K.comp χ)‖ ≤ σ →
      ‖(R.comp P).comp (1-χ)‖ ≤ H₀/L → ‖(1-χ).comp (P.comp R)‖ ≤ H₀/L →
      4*ρ*‖Q‖ ≤ 1/2 →
      (∀ v u : formGraph 0,
        inner ℂ v (T u) = inner ℂ v (halfShiftReferencePencil N Tout Tin u) +
          inner ℂ (formGraphValue 0 v) (K (formGraphValue 0 u) + Q (formGraphValue 0 u))) →
      Function.Injective T := by
  obtain ⟨L,hL,σ,hσ,h⟩ := exists_shell_width_and_compression_for_perturbed_bridge (H := CellL2) hρ hB hH
  refine ⟨L,hL,σ,hσ,?_⟩
  intro N Tout Tin T Y hY K P χ Q R hR hK hP hχ hPK hcomp hleft hright hsmall hT
  apply (injective_iff_map_eq_zero T).mpr
  intro u hu
  have he := weakKernel_value_add_referenceCrossing_eq_zero hY K Q hT u hu
  have hnorm := h R K P χ Q hR hK hP hχ hPK hcomp hleft hright hsmall
    (formGraphValue 0 u) 0 he
  apply formGraph_zero_of_value_zero 0 u
  exact norm_le_zero_iff.mp (by simpa only [norm_zero,mul_zero] using hnorm)

end PeriodicAcoustic.Class39
