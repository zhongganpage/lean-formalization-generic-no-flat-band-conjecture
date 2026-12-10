import PeriodicAcoustic.MomentumPairing
import PeriodicAcoustic.VariableScalarConductivity

/-! One-coordinate integration by parts gives uniform decay of the
matrix elements of fast characters at any real Bloch phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

private theorem characterL2Mul_norm_le (r : Index) (f : CellL2) :
    ‖characterL2Mul r f‖ ≤ ‖f‖ := by
  calc
    _ ≤ 1 * ‖f‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [characterL2Mul_ae r f] with x hx
      rw [hx,norm_mul]
      exact mul_le_mul_of_nonneg_right
        (((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm) (norm_nonneg _)
    _ = _ := one_mul _

/-- Moving the same real covariant momentum through the two sides of a
character multiplier leaves precisely its Fourier shift. -/
theorem character_pairing_momentum_commutator (k : Phase) (r : Index) (j : Fin 3)
    (v u : formGraph k) :
    ((2*Real.pi*(r j : ℝ) : ℝ) : ℂ) *
        inner ℂ (formGraphValue k v) (characterL2Mul r (formGraphValue k u)) =
      inner ℂ (formGraphGrad k j v) (characterL2Mul r (formGraphValue k u)) -
        inner ℂ (formGraphValue k v) (characterL2Mul r (formGraphGrad k j u)) := by
  have h := formGraphGrad_pairing k j v (characterGraphMul k r u)
  rw [characterGraphMul_value,characterGraphMul_grad,inner_add_right,inner_smul_right] at h
  exact eq_sub_of_add_eq' h.symm

/-- The character matrix element on any pair of form-domain vectors has a
decay bound controlled by their shifted gradients in one coordinate. -/
theorem character_pairing_bound (k : Phase) (r : Index) (j : Fin 3) (v u : formGraph k) :
    (2*Real.pi*|(r j : ℝ)|) *
        ‖inner ℂ (formGraphValue k v) (characterL2Mul r (formGraphValue k u))‖ ≤
      ‖formGraphGrad k j v‖ * ‖formGraphValue k u‖ +
        ‖formGraphValue k v‖ * ‖formGraphGrad k j u‖ := by
  have h := congrArg norm (character_pairing_momentum_commutator k r j v u)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  rw [h]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (characterL2Mul_norm_le r _) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (characterL2Mul_norm_le r _) (norm_nonneg _))

/-- The character bound in the weak-fibre representation. -/
theorem character_pairing_bound_formVector {k : Phase} (r : Index) (j : Fin 3)
    (v u : FormVector k) :
    (2*Real.pi*|(r j : ℝ)|) * ‖inner ℂ v.val (characterL2Mul r u.val)‖ ≤
      ‖v.grad j‖ * ‖u.val‖ + ‖v.val‖ * ‖u.grad j‖ := by
  simpa only [← show ∀ w : formGraph k, (formGraphEquiv k w).val = formGraphValue k w from
    fun _ => rfl, ← show ∀ (w : formGraph k) (i : Fin 3),
      (formGraphEquiv k w).grad i = formGraphGrad k i w from fun _ _ => rfl,
    Equiv.apply_symm_apply] using
      character_pairing_bound k r j ((formGraphEquiv k).symm v) ((formGraphEquiv k).symm u)

private theorem smoothL2Mul_norm_le (f : Cell → ℂ) (hf : SmoothPeriodicScalar f)
    (u : CellL2) :
    ‖smoothL2Mul f hf u‖ ≤ ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousScalarL2Mul_ae ⟨f,hf.continuous⟩ u] with x hx
  change ‖continuousScalarL2Mul ⟨f,hf.continuous⟩ u x‖ ≤ _
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right ((⟨f,hf.continuous⟩ : C(Cell, ℂ)).norm_coe_le_norm x)
    (norm_nonneg _)

/-- The character estimate with a smooth complex envelope. The two
constants are the sup norms of the envelope and its coordinate momentum. -/
theorem smooth_character_pairing_bound (k : Phase) (r : Index) (j : Fin 3)
    (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) (v u : formGraph k) :
    let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
    let Mj := ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖
    (2*Real.pi*|(r j : ℝ)|) *
        ‖inner ℂ (formGraphValue k v)
          (characterL2Mul r (smoothL2Mul f hf (formGraphValue k u)))‖ ≤
      M * (‖formGraphGrad k j v‖ * ‖formGraphValue k u‖ +
        ‖formGraphValue k v‖ * ‖formGraphGrad k j u‖) +
        Mj * ‖formGraphValue k v‖ * ‖formGraphValue k u‖ := by
  dsimp only
  obtain ⟨G,hG⟩ := exists_smoothGraphMultiplier k f hf
  have h := character_pairing_bound k r j v (G u)
  rw [hG.value,hG.grad] at h
  refine h.trans ?_
  let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
  let Mj := ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖
  have hg : ‖smoothL2Mul f hf (formGraphGrad k j u) +
      smoothL2Mul (scalarMomentum j f) (smooth_scalarMomentum hf j) (formGraphValue k u)‖ ≤
        M * ‖formGraphGrad k j u‖ + Mj * ‖formGraphValue k u‖ :=
    (norm_add_le _ _).trans (add_le_add (smoothL2Mul_norm_le f hf _)
      (smoothL2Mul_norm_le (scalarMomentum j f) (smooth_scalarMomentum hf j) _))
  refine (add_le_add (mul_le_mul_of_nonneg_left (smoothL2Mul_norm_le f hf _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hg (norm_nonneg _))).trans_eq ?_
  change ‖formGraphGrad k j v‖ * (M * ‖formGraphValue k u‖) +
      ‖formGraphValue k v‖ * (M * ‖formGraphGrad k j u‖ + Mj * ‖formGraphValue k u‖) =
    M * (‖formGraphGrad k j v‖ * ‖formGraphValue k u‖ +
      ‖formGraphValue k v‖ * ‖formGraphGrad k j u‖) +
      Mj * ‖formGraphValue k v‖ * ‖formGraphValue k u‖
  ring

/-- The composed multiplier is the literal product of the smooth envelope
and the character. -/
theorem smooth_character_multiplier_ae (r : Index) (f : Cell → ℂ)
    (hf : SmoothPeriodicScalar f) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell),
      characterL2Mul r (smoothL2Mul f hf u) x = (f x * mFourier r x) * u x := by
  filter_upwards [characterL2Mul_ae r (smoothL2Mul f hf u),
    continuousScalarL2Mul_ae ⟨f,hf.continuous⟩ u] with x hchar hf'
  rw [hchar,show smoothL2Mul f hf u x = f x * u x from hf']
  ring

/-- The smooth fast oscillation bound for any two weak-fibre vectors.
For a coordinate with nonzero carrier label the denominator is linear
in the carrier scale. -/
theorem smooth_fast_character_pairing_le {k : Phase} (q : Index) (j : Fin 3)
    (N : ℕ) (hN : 0 < N) (hq : q j ≠ 0) (f : Cell → ℂ)
    (hf : SmoothPeriodicScalar f) (v u : FormVector k) :
    let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
    let Mj := ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖
    ‖inner ℂ v.val (characterL2Mul ((N : ℤ) • q) (smoothL2Mul f hf u.val))‖ ≤
      (M * (‖v.grad j‖ * ‖u.val‖ + ‖v.val‖ * ‖u.grad j‖) +
        Mj * ‖v.val‖ * ‖u.val‖) / (2*Real.pi*(N:ℝ)*|(q j : ℝ)|) := by
  dsimp only
  let r : Index := (N : ℤ) • q
  have h := smooth_character_pairing_bound k r j f hf
    ((formGraphEquiv k).symm v) ((formGraphEquiv k).symm u)
  have h' := by
    simpa only [← show ∀ w : formGraph k, (formGraphEquiv k w).val = formGraphValue k w from
      fun _ => rfl, ← show ∀ (w : formGraph k) (i : Fin 3),
        (formGraphEquiv k w).grad i = formGraphGrad k i w from fun _ _ => rfl,
      Equiv.apply_symm_apply] using h
  have hr : (r j : ℝ) = (N : ℝ) * (q j : ℝ) := by
    simp [r,zsmul_eq_mul]
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqR : (q j : ℝ) ≠ 0 := by exact_mod_cast hq
  have hden : 0 < 2*Real.pi*(N:ℝ)*|(q j : ℝ)| :=
    mul_pos (mul_pos (by positivity) hNR) (abs_pos.mpr hqR)
  rw [hr,abs_mul,abs_of_pos hNR,← mul_assoc] at h'
  apply (le_div_iff₀ hden).mpr
  rw [mul_comm]
  exact h'

/-- A Rayleigh ceiling for any vector of a real fibre controls each
coordinate of its covariant gradient. -/
theorem coordinateGrad_norm_le_of_rayleighCeiling {k : Phase} {A : Field}
    (hA : BoundedField A) {a B : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hB : 0 ≤ B) (j : Fin 3) (u : FormVector k)
    (hu : (weakForm A u u).re ≤ B * ‖u.val‖^2) :
    ‖u.grad j‖ ≤ Real.sqrt (B/a) * ‖u.val‖ := by
  have hParseval :
      (∑ i, ‖u.grad i‖^2) = kinetic k (mFourierCoeff u.val) := by
    rw [kinetic,(gradient_parseval k u.val u.grad u.grad_coeff).tsum_eq]
    exact Finset.sum_congr rfl fun i _ =>
      (mass_eq_norm (u.grad i)).symm.trans (mass_fourierCoeff (u.grad i))
  have hGrad : ‖u.grad j‖^2 ≤ kinetic k (mFourierCoeff u.val) := by
    rw [← hParseval]
    exact Finset.single_le_sum (fun i _ => sq_nonneg ‖u.grad i‖) (Finset.mem_univ j)
  have hSquare : ‖u.grad j‖^2 ≤ (B/a)*‖u.val‖^2 := by
    calc
      _ ≤ (B*‖u.val‖^2)/a := (le_div_iff₀ ha).mpr (by
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_left hGrad ha.le).trans ((weakForm_floor hA hell u).trans hu))
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rwa [mul_pow,Real.sq_sqrt (div_nonneg hB ha.le)]

/-- A common Rayleigh ceiling supplies the fast matrix element estimate
on a spectral shell. The constant and the factor of the gradient energy
are independent of the chosen real phase. -/
theorem smooth_fast_character_pairing_le_of_rayleighCeiling {k : Phase} {A : Field}
    (hA : BoundedField A) {a B : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hB : 0 ≤ B) (q : Index) (j : Fin 3)
    (N : ℕ) (hN : 0 < N) (hq : q j ≠ 0) (f : Cell → ℂ)
    (hf : SmoothPeriodicScalar f) (v u : FormVector k)
    (hv : (weakForm A v v).re ≤ B * ‖v.val‖^2)
    (hu : (weakForm A u u).re ≤ B * ‖u.val‖^2) :
    let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
    let Mj := ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖
    ‖inner ℂ v.val (characterL2Mul ((N : ℤ) • q) (smoothL2Mul f hf u.val))‖ ≤
      ((2*M+Mj) * Real.sqrt (B/a+1) * ‖v.val‖ * ‖u.val‖) /
        (2*Real.pi*(N:ℝ)*|(q j : ℝ)|) := by
  let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
  let Mj := ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖
  let R := Real.sqrt (B/a+1)
  let d := 2*Real.pi*(N:ℝ)*|(q j : ℝ)|
  change _ ≤ ((2*M+Mj)*R*‖v.val‖*‖u.val‖)/d
  have hR : 1 ≤ R := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1:ℝ) ≤ B/a+1 by linarith only [div_nonneg hB ha.le])
  have hroot : Real.sqrt (B/a) ≤ R := Real.sqrt_le_sqrt (by linarith)
  have hw (w : FormVector k) (hh : (weakForm A w w).re ≤ B*‖w.val‖^2) :
      ‖w.grad j‖ ≤ R*‖w.val‖ :=
    (coordinateGrad_norm_le_of_rayleighCeiling hA ha hell hB j w hh).trans
      (mul_le_mul_of_nonneg_right hroot (norm_nonneg _))
  have hgrad : ‖v.grad j‖*‖u.val‖ + ‖v.val‖*‖u.grad j‖ ≤
      (R*‖v.val‖)*‖u.val‖ + ‖v.val‖*(R*‖u.val‖) :=
    add_le_add (mul_le_mul_of_nonneg_right (hw v hv) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hw u hu) (norm_nonneg _))
  have hMj : Mj ≤ Mj*R := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (norm_nonneg
      (⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ)))
  have hd : 0 ≤ d := by positivity
  refine (smooth_fast_character_pairing_le q j N hN hq f hf v u).trans
    (div_le_div_of_nonneg_right ?_ hd)
  calc
    M*(‖v.grad j‖*‖u.val‖ + ‖v.val‖*‖u.grad j‖) + Mj*‖v.val‖*‖u.val‖ ≤
        M*((R*‖v.val‖)*‖u.val‖ + ‖v.val‖*(R*‖u.val‖)) + Mj*‖v.val‖*‖u.val‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _)) le_rfl
    _ = (2*M*R+Mj) * ‖v.val‖ * ‖u.val‖ := by ring
    _ ≤ (2*M*R+Mj*R) * ‖v.val‖ * ‖u.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hMj)
        (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end PeriodicAcoustic.Class43
