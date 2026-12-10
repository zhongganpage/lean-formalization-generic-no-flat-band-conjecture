import PeriodicAcoustic.AxialProjection
import PeriodicAcoustic.PhysicalAnalyticPersistence

/-! A single axial Fourier sector has strictly positive shifted form for a
suitable real longitudinal phase, for any prescribed energy. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem component_energy_le (k : Phase) (v : FormVector k) (j : Fin 3) :
    ‖v.grad j‖^2 ≤ kinetic k (mFourierCoeff v.val) := by
  rw [kinetic, (gradient_parseval k v.val v.grad v.grad_coeff).tsum_eq]
  have h (i : Fin 3) : ∫ x, ‖v.grad i x‖^2 = ‖v.grad i‖^2 :=
    (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  simp_rw [h]
  exact Finset.single_le_sum (fun i _ => sq_nonneg ‖v.grad i‖) (Finset.mem_univ j)

/-- The full elliptic energy dominates the exact first-coordinate energy of a
slice, regardless of its transverse frequencies and of the other tensor entries. -/
theorem axialSlice_formPencil_lower (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 ≤ a) (hell : RealElliptic A a) (r : ℤ) (E : ℝ) (k : Phase)
    (u : formGraph 0) (hu : axialProjection r u = u) :
    (a * (2*Real.pi*r + k 0)^2 - E) * ‖formGraphValue 0 u‖^2 ≤
      (inner ℂ u (formPencil A hA E k u)).re := by
  let f := formGraphEquiv k (formGraphShift 0 k u)
  have hu' : formGraphGrad 0 0 u = ((2*Real.pi*r : ℝ) : ℂ) • formGraphValue 0 u := by
    have h := axialProjection_first_grad 0 r u
    change formGraphGrad 0 0 (axialProjection r u) = _ • formGraphValue 0 (axialProjection r u) at h
    simpa only [hu, Pi.zero_apply, add_zero] using h
  have hgrad : f.grad 0 = ((2*Real.pi*r + k 0 : ℝ) : ℂ) • formGraphValue 0 u := by
    change formGraphGrad k 0 (formGraphShift 0 k u) = _
    rw [formGraphGrad_shift, hu', Pi.zero_apply, sub_zero, Complex.ofReal_add, add_smul]
  have hk := component_energy_le k f 0
  rw [hgrad, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hk
  have hquad := (mul_le_mul_of_nonneg_left hk ha).trans (weakForm_floor hA hell f)
  rw [inner_formPencil_physical, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hnorm : (inner ℂ (formGraphValue 0 u) (formGraphValue 0 u)).re =
      ‖formGraphValue 0 u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hnorm, sub_mul, mul_assoc]
  exact sub_le_sub_right hquad _

/-- For each fixed sector and energy a real phase makes the restriction of
the physical complex pencil strictly positive on all nonzero sector vectors. -/
theorem exists_positive_axial_slice (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (r : ℤ) (E : ℝ) :
    ∃ t : ℝ, ∀ u : formGraph 0, u ≠ 0 → axialProjection r u = u →
      0 < (inner ℂ u (complexFormPencil A hA E (fun j => if j = 0 then (t : ℂ) else 0) u)).re := by
  let t := Real.sqrt ((|E| + 1)/a) - 2*Real.pi*r
  let k : Phase := fun j => if j = 0 then t else 0
  have hphase : (fun i => (k i : ℂ)) = (fun i : Fin 3 => if i = 0 then (t : ℂ) else 0) := by
    ext i
    by_cases h : i = 0 <;> simp [k, h]
  have hpos : 0 < a * (2*Real.pi*r + k 0)^2 - E := by
    have h : 2*Real.pi*r + k 0 = Real.sqrt ((|E|+1)/a) := by dsimp [k,t]; ring
    have hcancel : a * ((|E|+1)/a) = |E|+1 := by field_simp
    rw [h, Real.sq_sqrt (by positivity), hcancel]
    linarith [le_abs_self E]
  refine ⟨t, fun u hu hslice => ?_⟩
  rw [← hphase, ← formPencil_eq_complexFormPencil]
  exact (mul_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr
    (fun hv => hu (formGraph_zero_of_value_zero 0 u hv))))).trans_le
      (axialSlice_formPencil_lower A hA a ha.le hell r E k u hslice)

end PeriodicAcoustic
