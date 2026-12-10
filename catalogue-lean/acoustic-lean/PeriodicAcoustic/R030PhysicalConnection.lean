import PeriodicAcoustic.R030MagneticCoefficients
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp

/-! Real coordinate differentiation and the literal magnetic connection. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Remark030

def coordinateDerivative (j : Fin 2) (f : Position → ℂ) (p : Position) : ℂ :=
  deriv (fun t => f (coordinateSlice j p t)) (coordinateValue j p)

def CoordinateDifferentiableAt (j : Fin 2) (f : Position → ℂ) (p : Position) : Prop :=
  DifferentiableAt ℝ (fun t => f (coordinateSlice j p t)) (coordinateValue j p)

private theorem coordinateSlice_at (j : Fin 2) (p : Position) :
    coordinateSlice j p (coordinateValue j p) = p := by
  fin_cases j <;> simp [coordinateSlice, coordinateValue]

private theorem coord_hasDerivAt {j : Fin 2} {f : Position → ℂ} {p : Position}
    (hf : CoordinateDifferentiableAt j f p) :
    HasDerivAt (fun t => f (coordinateSlice j p t))
      (coordinateDerivative j f p) (coordinateValue j p) :=
  hf.hasDerivAt

private theorem trigonometric_coordinateDifferentiable (j : Fin 2) (f : Trigonometric)
    (p : Position) : CoordinateDifferentiableAt j f.val p := by
  obtain ⟨c,hc⟩ := trigonometricAlgebra_expansion f.val f.property
  have hd := HasDerivAt.fun_sum (u := c.support) fun n _ =>
    (character_hasCoordinateDerivative j n p).const_mul (c n)
  have he : (fun t => f.val (coordinateSlice j p t)) =
      fun t => ∑ n ∈ c.support, c n * character n (coordinateSlice j p t) :=
    funext fun t => hc _
  unfold CoordinateDifferentiableAt
  rw [he]
  exact hd.differentiableAt

private def inverseTextureNorm (p : Position) : ℂ :=
  (Real.sqrt (textureNormSq p.1 p.2) : ℂ)⁻¹

private theorem inverseTextureNorm_coordinateDifferentiable (j : Fin 2) (p : Position) :
    CoordinateDifferentiableAt j inverseTextureNorm p := by
  have hq : DifferentiableAt ℝ (fun t =>
      textureNormSq (coordinateSlice j p t).1 (coordinateSlice j p t).2)
      (coordinateValue j p) := by
    simp only [textureNormSq_eq]
    fin_cases j <;> simp [coordinateSlice, coordinateValue] <;> fun_prop
  have hpos : 0 < textureNormSq p.1 p.2 :=
    zero_lt_one.trans_le (textureNormSq_one_le _ _)
  have hqne : textureNormSq (coordinateSlice j p (coordinateValue j p)).1
      (coordinateSlice j p (coordinateValue j p)).2 ≠ 0 := by
    rw [coordinateSlice_at]
    exact hpos.ne'
  have hsne : (Real.sqrt (textureNormSq (coordinateSlice j p (coordinateValue j p)).1
      (coordinateSlice j p (coordinateValue j p)).2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (by
      rw [coordinateSlice_at]; exact hpos.le) hqne.symm)).ne'
  exact (((hq.sqrt hqne).hasDerivAt.ofReal_comp).inv hsne).differentiableAt

private theorem projector_eq_scaledPauli (p : Position) :
    projector p.1 p.2 = (1 / 2 : ℂ) • (1 + pauli
      (inverseTextureNorm p * (trigonometricTexture 0).val p)
      (inverseTextureNorm p * (trigonometricTexture 1).val p)
      (inverseTextureNorm p * (trigonometricTexture 2).val p)) := by
  unfold projector
  congr 2
  simp [normalizedTexture, inverseTextureNorm, trigonometricTexture, div_eq_mul_inv, mul_comm]

private theorem coordinateHasDerivAt_scaledTexture (j : Fin 2) (p : Position) (i : Fin 3) :
    HasDerivAt (fun t => inverseTextureNorm (coordinateSlice j p t) *
      (trigonometricTexture i).val (coordinateSlice j p t))
      (inverseTextureNorm p * (trigonometricDerivative j (trigonometricTexture i)).val p +
        coordinateDerivative j inverseTextureNorm p * (trigonometricTexture i).val p)
      (coordinateValue j p) := by
  have h := (coord_hasDerivAt (inverseTextureNorm_coordinateDifferentiable j p)).mul
    (coord_hasDerivAt (trigonometric_coordinateDifferentiable j (trigonometricTexture i) p))
  change HasDerivAt (fun t => inverseTextureNorm (coordinateSlice j p t) *
    (trigonometricTexture i).val (coordinateSlice j p t)) _ _ at h
  have hderiv : coordinateDerivative j (trigonometricTexture i).val p =
      (trigonometricDerivative j (trigonometricTexture i)).val p := rfl
  rw [add_comm, ← hderiv]
  simpa only [coordinateSlice_at] using h

def projectorPartial (j : Fin 2) (p : Position) : MagneticMatrix :=
  fun i l => coordinateDerivative j (fun r => projector r.1 r.2 i l) p

private def normalizedTexturePartial (j : Fin 2) (p : Position) (i : Fin 3) : ℂ :=
  inverseTextureNorm p * (trigonometricDerivative j (trigonometricTexture i)).val p +
    coordinateDerivative j inverseTextureNorm p * (trigonometricTexture i).val p

private theorem projector_explicit_hasDerivAt (j : Fin 2) (p : Position) (i l : Fin 2) :
    HasDerivAt (fun t => projector (coordinateSlice j p t).1 (coordinateSlice j p t).2 i l)
      (((1 / 2 : ℂ) • pauli (normalizedTexturePartial j p 0)
        (normalizedTexturePartial j p 1) (normalizedTexturePartial j p 2)) i l)
      (coordinateValue j p) := by
  simp_rw [projector_eq_scaledPauli]
  fin_cases i <;> fin_cases l
  · simpa [pauli, normalizedTexturePartial] using
      ((coordinateHasDerivAt_scaledTexture j p 2).const_add 1).const_mul (1 / 2 : ℂ)
  · simpa [pauli, normalizedTexturePartial] using ((coordinateHasDerivAt_scaledTexture j p 0).sub
      ((coordinateHasDerivAt_scaledTexture j p 1).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  · simpa [pauli, normalizedTexturePartial] using ((coordinateHasDerivAt_scaledTexture j p 0).add
      ((coordinateHasDerivAt_scaledTexture j p 1).const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  · simpa [pauli, normalizedTexturePartial] using
      (((coordinateHasDerivAt_scaledTexture j p 2).neg).const_add 1).const_mul (1 / 2 : ℂ)

private theorem projectorPartial_eq (j : Fin 2) (p : Position) :
    projectorPartial j p = (1 / 2 : ℂ) • pauli (normalizedTexturePartial j p 0)
      (normalizedTexturePartial j p 1) (normalizedTexturePartial j p 2) := by
  ext i l
  exact (projector_explicit_hasDerivAt j p i l).deriv

theorem projector_partial_hasDerivAt (j : Fin 2) (p : Position) (i l : Fin 2) :
    HasDerivAt (fun t => projector (coordinateSlice j p t).1 (coordinateSlice j p t).2 i l)
      (projectorPartial j p i l) (coordinateValue j p) := by
  rw [projectorPartial_eq]
  exact projector_explicit_hasDerivAt j p i l

/-- The literal Pauli connection equals the differential commutator of the projector. -/
def magneticConnection (j : Fin 2) (p : Position) : MagneticMatrix :=
  commutator (projector p.1 p.2) (projectorPartial j p)

theorem magneticConnection_eq_rational (j : Fin 2) (p : Position) :
    magneticConnection j p = (textureNormSq p.1 p.2 : ℂ)⁻¹ •
      (fun i l => (connectionNumerator j i l).val p : MagneticMatrix) := by
  have hq : 0 ≤ textureNormSq p.1 p.2 := zero_le_one.trans (textureNormSq_one_le _ _)
  have hs : inverseTextureNorm p ^ 2 = (textureNormSq p.1 p.2 : ℂ)⁻¹ := by
    unfold inverseTextureNorm
    rw [inv_pow]
    congr 1
    exact_mod_cast Real.sq_sqrt hq
  rw [magneticConnection, projector_eq_scaledPauli, projectorPartial_eq]
  unfold normalizedTexturePartial
  rw [normalizedPauli_connection, connectionNumerator_apply]
  have hc : Complex.I * inverseTextureNorm p ^ 2 / 2 =
      (textureNormSq p.1 p.2 : ℂ)⁻¹ * (Complex.I / 2) := by
    rw [hs]
    ring
  ext i l
  simp only [hc, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rfl

private theorem projectorPartial_tangent (j : Fin 2) (p : Position) :
    projectorPartial j p * projector p.1 p.2 + projector p.1 p.2 * projectorPartial j p =
      projectorPartial j p := by
  ext i l
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun k _ =>
    (projector_partial_hasDerivAt j p i k).mul (projector_partial_hasDerivAt j p k l)
  have he : (fun t => ∑ k : Fin 2,
        projector (coordinateSlice j p t).1 (coordinateSlice j p t).2 i k *
        projector (coordinateSlice j p t).1 (coordinateSlice j p t).2 k l) =
      fun t => projector (coordinateSlice j p t).1 (coordinateSlice j p t).2 i l := by
    funext t
    exact congr_fun (congr_fun (projector_idempotent _ _) i) l
  simp only [Pi.mul_apply] at h
  rw [he] at h
  have hd := h.deriv
  rw [(projector_partial_hasDerivAt j p i l).deriv] at hd
  simpa only [Matrix.add_apply, Matrix.mul_apply, coordinateSlice_at, ← Finset.sum_add_distrib]
    using hd.symm

theorem magneticConnection_parallel (j : Fin 2) (p : Position) :
    projectorPartial j p + commutator (magneticConnection j p) (projector p.1 p.2) = 0 :=
  projector_connection_parallel (projector_idempotent _ _) (projectorPartial_tangent j p)

theorem projectorPartial_hermitian (j : Fin 2) (p : Position) :
    (projectorPartial j p).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i l
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (coordinateValue j p) (projector_partial_hasDerivAt j p l i)
  have hf : (fun t => star (projector (coordinateSlice j p t).1
        (coordinateSlice j p t).2 l i)) =
      fun t => projector (coordinateSlice j p t).1 (coordinateSlice j p t).2 i l :=
    funext fun t => (projector_hermitian _ _).apply i l
  change HasDerivAt (fun t => star (projector (coordinateSlice j p t).1
    (coordinateSlice j p t).2 l i)) (star (projectorPartial j p l i)) _ at h
  rw [hf] at h
  exact h.deriv.symm.trans (projector_partial_hasDerivAt j p i l).deriv

theorem magneticConnection_skewHermitian (j : Fin 2) (p : Position) :
    (magneticConnection j p)ᴴ = -magneticConnection j p := by
  simp only [magneticConnection, commutator, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, (projectorPartial_hermitian j p).eq,
    (projector_hermitian p.1 p.2).eq, neg_sub]

abbrev MagneticSection := Position → Fin 2 → ℂ

def projectSection (u : MagneticSection) : MagneticSection :=
  fun p => (projector p.1 p.2).mulVec (u p)

def magneticSectionPartial (j : Fin 2) (u : MagneticSection) : MagneticSection :=
  fun p i => coordinateDerivative j (fun x => u x i) p

private theorem projectSection_partial_product (j : Fin 2) (u : MagneticSection)
    (p : Position) (hu : ∀ i, CoordinateDifferentiableAt j (fun x => u x i) p) :
    magneticSectionPartial j (projectSection u) p =
      (projectorPartial j p).mulVec (u p) + (projector p.1 p.2).mulVec (magneticSectionPartial j u p) := by
  funext i
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun l _ =>
    (projector_partial_hasDerivAt j p i l).mul (coord_hasDerivAt (hu l))
  simp only [Pi.mul_apply, coordinateSlice_at, Finset.sum_add_distrib] at h
  exact h.deriv

def covariantCoordinate (j : Fin 2) (u : MagneticSection) : MagneticSection :=
  fun p => magneticSectionPartial j u p + (magneticConnection j p).mulVec (u p)

theorem covariantCoordinate_projectSection (j : Fin 2) (u : MagneticSection) (p : Position)
    (hu : ∀ i, CoordinateDifferentiableAt j (fun x => u x i) p) :
    covariantCoordinate j (projectSection u) p = projectSection (covariantCoordinate j u) p := by
  have h := congrArg (fun M : MagneticMatrix => M.mulVec (u p)) (magneticConnection_parallel j p)
  simp only [commutator, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.zero_mulVec,
    ← Matrix.mulVec_mulVec] at h
  change magneticSectionPartial j (projectSection u) p +
      (magneticConnection j p).mulVec ((projector p.1 p.2).mulVec (u p)) =
    (projector p.1 p.2).mulVec (magneticSectionPartial j u p + (magneticConnection j p).mulVec (u p))
  rw [projectSection_partial_product j u p hu, Matrix.mulVec_add]
  linear_combination (norm := abel) h

/-- Both chiral differential Bloch factors on periodic representatives. -/
def magneticBlochFactor (sign : ℂ) (k : Fin 2 → ℂ) (u : MagneticSection) : MagneticSection :=
  fun p => (-Complex.I) • (covariantCoordinate 0 u p + (sign * Complex.I) • covariantCoordinate 1 u p) +
    (k 0 + sign * Complex.I * k 1) • u p

theorem magneticBlochFactor_projectSection (sign : ℂ) (k : Fin 2 → ℂ) (u : MagneticSection)
    (p : Position) (hu : ∀ j i, CoordinateDifferentiableAt j (fun x => u x i) p) :
    magneticBlochFactor sign k (projectSection u) p = projectSection (magneticBlochFactor sign k u) p := by
  unfold magneticBlochFactor
  rw [covariantCoordinate_projectSection _ _ _ (hu 0),
    covariantCoordinate_projectSection _ _ _ (hu 1)]
  simp only [projectSection, Matrix.mulVec_add, Matrix.mulVec_smul]

end PeriodicAcoustic.Remark030
