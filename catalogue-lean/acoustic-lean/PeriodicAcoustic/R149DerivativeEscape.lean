import PeriodicAcoustic.WeakFibre
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Tactic

/-! First derivative escape of an entire reduced Bloch cluster. -/

noncomputable section

open Filter Set Matrix
open scoped Topology Matrix ComplexConjugate

namespace PeriodicAcoustic.Remark149

/-- If the first derivative of the entire reduced crossing is invertible,
its determinant is nonzero for every sufficiently small nonzero step. -/
theorem eventually_det_ne_zero_of_first_derivative {n : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hF : F 0 = 0) (hDer : ∀ i j, HasDerivAt (fun t => F t i j) (D i j) 0)
    (hD : D.det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, (F t).det ≠ 0 := by
  let G (t : ℝ) := (t⁻¹ : ℂ) • F t
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 D) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    have hz : F 0 i j = 0 := congrFun (congrFun hF i) j
    have hEq : slope (fun t => F t i j) 0 = fun t => G t i j := by
      funext t
      rw [slope_def_module]
      simp [G, hz]
    rw [← hEq]
    exact (hDer i j).tendsto_slope
  have hCont : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
    continuous_id.matrix_det
  have hd := hCont.continuousAt.tendsto.comp hG
  have hopen : IsOpen {z : ℂ | z ≠ 0} := isClosed_singleton.isOpen_compl
  have hNear := hd.eventually (hopen.mem_nhds hD)
  filter_upwards [hNear] with t ht hz
  exact ht (by simp [G, hz])

/-- A full local reduction identifies presence at E with the determinant
of the shifted crossing. An invertible first derivative omits E. -/
theorem omitted_of_reduced_first_derivative {n : ℕ} (A : Field) (E : ℝ) (k v : Phase)
    (F : ℝ → Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin n) (Fin n) ℂ)
    (hF : F 0 = 0) (hDer : ∀ i j, HasDerivAt (fun t => F t i j) (D i j) 0)
    (hD : D.det ≠ 0)
    (hRed : ∀ᶠ t : ℝ in 𝓝 0, Present A (k + t • v) E ↔ (F t).det = 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ¬ Present A (k+t • v) E := by
  filter_upwards [eventually_det_ne_zero_of_first_derivative F D hF hDer hD,
    nhdsWithin_le_nhds hRed] with t ht hred hp
  exact ht (hred.mp hp)

/-- For the whole two-state crossing, any nonzero off-diagonal tangent
entry gives a strictly negative real determinant. -/
theorem offDiagonal_det_real_neg (b z : ℂ) (hz : z ≠ 0) :
    ((!![(0 : ℂ), conj z; z, b] : Matrix (Fin 2) (Fin 2) ℂ).det).re < 0 := by
  simp only [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, zero_mul, zero_sub, Complex.neg_re, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  have hp := Complex.normSq_pos.mpr hz
  rw [Complex.normSq_apply] at hp
  nlinarith only [hp]

end PeriodicAcoustic.Remark149
