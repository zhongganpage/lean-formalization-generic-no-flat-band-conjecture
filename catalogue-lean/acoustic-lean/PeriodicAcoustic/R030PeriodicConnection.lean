import PeriodicAcoustic.R030PhysicalConnection
import PeriodicAcoustic.R030RegularPauliZero
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The literal connection and its Bloch factors preserve smooth torus sections. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Remark030

def LatticePeriodic {V : Type*} (f : Position → V) : Prop :=
  ∀ (p : Position) (m n : ℤ), f (p.1 + m, p.2 + n) = f p

theorem coordinateDerivative_latticePeriodic (j : Fin 2) {f : Position → ℂ}
    (hf : LatticePeriodic f) : LatticePeriodic (coordinateDerivative j f) := by
  intro p m n
  fin_cases j
  · change deriv (fun t => f (t, p.2 + n)) (p.1 + m) = deriv (fun t => f (t,p.2)) p.1
    rw [← deriv_comp_add_const (fun t => f (t, p.2 + n)) (m : ℝ) p.1]
    rw [show (fun t => f (t + (m : ℝ), p.2 + n)) = fun t => f (t, p.2) from
      funext fun t => hf (t, p.2) m n]
  · change deriv (fun t => f (p.1 + m,t)) (p.2 + n) = deriv (fun t => f (p.1,t)) p.2
    rw [← deriv_comp_add_const (fun t => f (p.1 + m,t)) (n : ℝ) p.2]
    rw [show (fun t => f (p.1 + m, t + (n : ℝ))) = fun t => f (p.1, t) from
      funext fun t => hf (p.1, t) m n]

theorem projector_latticePeriodic : LatticePeriodic (fun p => projector p.1 p.2) := by
  intro p m n
  have h (i : Fin 3) : normalizedTexture (p.1 + m) (p.2 + n) i =
      normalizedTexture p.1 p.2 i := congrFun (normalizedTexture_periodic p.1 p.2 m n) i
  simp [projector, h]

theorem projectorPartial_latticePeriodic (j : Fin 2) : LatticePeriodic (projectorPartial j) := by
  intro p m n
  ext i l
  exact coordinateDerivative_latticePeriodic j
    (fun p a b => congrFun (congrFun (projector_latticePeriodic p a b) i) l) p m n

theorem magneticConnection_latticePeriodic (j : Fin 2) : LatticePeriodic (magneticConnection j) := by
  intro p m n
  change commutator (projector (p.1+m) (p.2+n)) (projectorPartial j (p.1+m,p.2+n)) =
    commutator (projector p.1 p.2) (projectorPartial j p)
  rw [show projector (p.1+m) (p.2+n) = projector p.1 p.2 from projector_latticePeriodic p m n,
    projectorPartial_latticePeriodic j p m n]

theorem northSection_latticePeriodic : LatticePeriodic northSection := by
  intro p m n
  have h (i : Fin 3) : normalizedTexture (p.1 + m) (p.2 + n) i =
      normalizedTexture p.1 p.2 i := congrFun (normalizedTexture_periodic p.1 p.2 m n) i
  simp [northSection, h]

theorem southSection_latticePeriodic : LatticePeriodic southSection := by
  intro p m n
  have h (i : Fin 3) : normalizedTexture (p.1 + m) (p.2 + n) i =
      normalizedTexture p.1 p.2 i := congrFun (normalizedTexture_periodic p.1 p.2 m n) i
  simp [southSection, h]

theorem magneticBlochFactor_latticePeriodic (sign : ℂ) (k : Fin 2 → ℂ)
    {u : MagneticSection} (hu : LatticePeriodic u) :
    LatticePeriodic (magneticBlochFactor sign k u) := by
  have hpartial (j : Fin 2) : LatticePeriodic (magneticSectionPartial j u) := by
    intro p m n
    funext i
    exact coordinateDerivative_latticePeriodic j (fun p m n => congrFun (hu p m n) i) p m n
  intro p m n
  simp only [magneticBlochFactor, covariantCoordinate, hpartial 0 p m n, hpartial 1 p m n,
    magneticConnection_latticePeriodic 0 p m n, magneticConnection_latticePeriodic 1 p m n, hu p m n]

theorem projector_component_smooth (i l : Fin 2) :
    ContDiff ℝ ⊤ (fun p : Position => projector p.1 p.2 i l) := by
  have h (j : Fin 3) : ContDiff ℝ ⊤ (fun p : Position => (normalizedTexture p.1 p.2 j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (normalizedTexture_smooth j)
  fin_cases i <;> fin_cases l <;> simp [projector, pauli] <;> fun_prop

private def coordinateAxis (j : Fin 2) : Position := if j = 0 then (1,0) else (0,1)

private theorem coordinateDerivative_eq_fderiv (j : Fin 2) {f : Position → ℂ} (p : Position)
    (hf : DifferentiableAt ℝ f p) :
    coordinateDerivative j f p = fderiv ℝ f p (coordinateAxis j) := by
  fin_cases j
  · have hs := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h := hf.hasFDerivAt.comp_hasDerivAt p.1 hs
    simpa [coordinateDerivative, coordinateSlice, coordinateValue, coordinateAxis, Function.comp_def] using h.deriv
  · have hs := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h := hf.hasFDerivAt.comp_hasDerivAt p.2 hs
    simpa [coordinateDerivative, coordinateSlice, coordinateValue, coordinateAxis, Function.comp_def] using h.deriv

theorem coordinateDerivative_smooth (j : Fin 2) {f : Position → ℂ}
    (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (coordinateDerivative j f) := by
  have he : coordinateDerivative j f = fun p => fderiv ℝ f p (coordinateAxis j) :=
    funext fun p => coordinateDerivative_eq_fderiv j p (hf.differentiable (by simp) p)
  rw [he]
  exact (hf.fderiv_right (by simp : (⊤ : WithTop ℕ∞) + 1 ≤ ⊤)).clm_apply contDiff_const

theorem magneticConnection_component_smooth (j i l : Fin 2) :
    ContDiff ℝ ⊤ (fun p => magneticConnection j p i l) := by
  have hp (i l : Fin 2) := projector_component_smooth i l
  have hpartial (i l : Fin 2) : ContDiff ℝ ⊤ (fun p => projectorPartial j p i l) :=
    coordinateDerivative_smooth j (hp i l)
  simp only [magneticConnection, commutator, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fun_prop

theorem magneticBlochFactor_component_smooth (sign : ℂ) (k : Fin 2 → ℂ)
    {u : MagneticSection} (hu : ∀ i, ContDiff ℝ ⊤ (fun p => u p i)) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun p => magneticBlochFactor sign k u p i) := by
  have hpartial (j i : Fin 2) : ContDiff ℝ ⊤ (fun p => magneticSectionPartial j u p i) :=
    coordinateDerivative_smooth j (hu i)
  have hconn (j i l : Fin 2) := magneticConnection_component_smooth j i l
  simp only [magneticBlochFactor, covariantCoordinate, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fun_prop

end PeriodicAcoustic.Remark030
