import PeriodicAcoustic.Class37DiagonalResidual
import PeriodicAcoustic.Class37TransversePotential

/-! The lower energy edge and explicit determinant margins used to join
the compact and high-energy phase-measure estimates. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Nonnegative free energy bounds the Schrödinger energy below by the
negative norm of the bounded potential. The empty-shell residual estimate
controls all Fourier coefficients simultaneously. -/
theorem transverseSchrodingerPresent_energy_ge_neg_norm
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hnonneg : ∀ x : TransversePhase, 0 ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) (b : TransversePhase) (E : ℝ)
    (hpres : TransverseSchrodingerPresent M V hV b E) :
    -‖transversePotential V hV‖ ≤ E := by
  by_contra! hE
  obtain ⟨u,hu,heq⟩ := transverseSchrodingerPresent_has_diagonal_residual M hMsym V hV b E hpres
  have hEneg : E < 0 := hE.trans_le (neg_nonpos.mpr (norm_nonneg _))
  have hgap (n : TransverseIndex) : -E ≤ |freeTransverseEnergy M (2*Real.pi) b n-E| := by
    have hfree : 0 ≤ freeTransverseEnergy M (2*Real.pi) b n := hnonneg _
    exact (show -E ≤ freeTransverseEnergy M (2*Real.pi) b n-E by linarith).trans (le_abs_self _)
  have hn := norm_shellComplement_le_of_diagonal_residual
    (mFourierBasis (d := Fin 2)) ∅ (freeTransverseEnergy M (2*Real.pi) b)
    (transversePotential V hV) u (neg_nonneg.mpr hEneg.le) heq (fun n _ => hgap n)
  simp only [shellProjection,Finset.sum_empty,sub_zero] at hn
  have hz := le_of_mul_le_mul_right hn (norm_pos_iff.mpr hu)
  linarith only [hz,hE]

theorem schrodingerBadPhases_eq_empty_below_norm
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hnonneg : ∀ x : TransversePhase, 0 ≤ transverseQuadratic M x)
    (V : TransverseCell → ℝ) (hV : Continuous V) (e g : ℝ)
    (h : e+g < -‖transversePotential V hV‖) :
    {b : TransversePhase | b ∈ transversePhaseBox (2*Real.pi) ∧
      ∃ E ∈ Icc (e-g) (e+g), TransverseSchrodingerPresent M V hV b E} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro b ⟨_,E,hE,hp⟩
  exact (hE.2.trans_lt h).not_ge
    (transverseSchrodingerPresent_energy_ge_neg_norm M hMsym hnonneg V hV b E hp)

/-- A positive quadratic floor provides both explicit margins required
by the planar shell estimate. -/
theorem transverseQuadratic_floor_diagonal_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    a ≤ M 0 0 ∧ a^2 ≤ M.det := by
  have hdiag : a ≤ M 0 0 := by
    simpa [transverseQuadratic,Fin.sum_univ_two] using hell ![1,0]
  have h00 := ha.trans_le hdiag
  let x : TransversePhase := ![-M 0 1,M 0 0]
  have hq : transverseQuadratic M x = M 0 0 * M.det := by
    simp [x,transverseQuadratic,Fin.sum_univ_two,Matrix.det_fin_two,hMsym 1 0]
    ring
  have hx := hell x
  rw [hq] at hx
  have hdiv : a*M 0 0 ≤ M.det := by
    apply le_of_mul_le_mul_left _ h00
    have hb : 0 ≤ a*(M 0 1)^2 := by positivity
    dsimp [x] at hx
    nlinarith only [hx,hb]
  exact ⟨hdiag,(show a^2 ≤ a*M 0 0 by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hdiag ha.le).trans hdiv⟩

theorem transverseQuadratic_floor_diagonal_det_pos (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) {a : ℝ} (ha : 0 < a)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    0 < M 0 0 ∧ 0 < M.det :=
  let h := transverseQuadratic_floor_diagonal_det M hMsym ha hell
  ⟨ha.trans_le h.1,(sq_pos_of_pos ha).trans_le h.2⟩

end PeriodicAcoustic.Class37
