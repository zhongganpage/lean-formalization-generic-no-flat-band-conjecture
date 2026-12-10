import PeriodicAcoustic.Class52PositiveSquares
import PeriodicAcoustic.Class49LowWindow

/-! Parseval for the actual positive stencil squares, with the normalized
Class 52 diagonal and a finite lower comparison on the entire weak graph. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- The physical stencil operator agrees almost everywhere with
multiplication by its finite Fourier polynomial. -/
theorem stencilOperator_ae (L : List (Index × ℂ)) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), stencilOperator L f x = stencilValue L x*f x := by
  induction L with
  | nil =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Cell)] with x hx
    simpa [stencilOperator,stencilValue] using hx
  | cons p L ih =>
    let a := characterL2Mul p.1 f
    let b := stencilOperator L f
    change ∀ᵐ x ∂(volume : Measure Cell),
      ((p.2 • a+b : CellL2) : Cell → ℂ) x = stencilValue (p::L) x*f x
    filter_upwards [Lp.coeFn_add (p.2 • a) b,Lp.coeFn_smul p.2 a,
      characterL2Mul_ae p.1 f,ih] with x hAdd hSmul hChar hRest
    change a x = _ at hChar
    change b x = _ at hRest
    simp only [hAdd,hSmul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hChar,hRest,
      stencilValue,List.map_cons,List.sum_cons]
    ring

private theorem stencil_normSq_ae (L : List (Index × ℂ)) (f : CellL2) :
    (fun x : Cell => Complex.normSq (stencilValue L x)*‖f x‖^2) =ᵐ[volume]
      (fun x : Cell => ‖stencilOperator L f x‖^2) := by
  filter_upwards [stencilOperator_ae L f] with x hx
  rw [hx,norm_mul,mul_pow,Complex.normSq_eq_norm_sq]

private theorem stencil_normSq_integrable (L : List (Index × ℂ)) (f : CellL2) :
    Integrable (fun x : Cell => Complex.normSq (stencilValue L x)*‖f x‖^2) :=
  ((Lp.memLp (stencilOperator L f)).integrable_norm_pow (by decide : 2 ≠ 0)).congr
    (stencil_normSq_ae L f).symm

private theorem stencil_normSq_integral (L : List (Index × ℂ)) (f : CellL2) :
    (∫ x : Cell, Complex.normSq (stencilValue L x)*‖f x‖^2) = ‖stencilOperator L f‖^2 := by
  rw [integral_congr_ae (stencil_normSq_ae L f)]
  exact (mass_fourierCoeff _).symm.trans (mass_eq_norm _)

private theorem axial_integral_eq_stencilOperators (f : CellL2) :
    (∫ x : Cell, alpha x*‖f x‖^2) =
      (1/50)*‖f‖^2+∑ j : Fin 5,
        ((squareWeightNumerator j : ℝ)/200)*‖stencilOperator (squareStencil j) f‖^2 := by
  let a (x : Cell) := (1/50)*‖f x‖^2
  let b (j : Fin 5) (x : Cell) :=
    ((squareWeightNumerator j : ℝ)/200)*(Complex.normSq (stencilValue (squareStencil j) x)*‖f x‖^2)
  have ha : Integrable a := ((Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _
  have hb (j : Fin 5) : Integrable (b j) := (stencil_normSq_integrable (squareStencil j) f).const_mul _
  have hmass := (mass_fourierCoeff f).symm.trans (mass_eq_norm f)
  calc
    _ = ∫ x : Cell, a x+∑ j : Fin 5, b j x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change alpha x*‖f x‖^2 = a x+∑ j : Fin 5, b j x
        rw [alpha_eq_positive_stencil_squares,add_mul,Finset.sum_mul]
        simp only [a,b,mul_assoc]
    _ = _ := by
      rw [integral_add ha (integrable_finsetSum _ (fun j _ => hb j)),
        integral_finsetSum _ (fun j _ => hb j)]
      simp only [a,b,integral_const_mul,stencil_normSq_integral,hmass]

/-- Exact decomposition of the real quadratic form into the positive
constant axial term, the free transverse form and the five square norms. -/
theorem weakForm_eq_stencilOperators {k : Phase} (u : FormVector k) :
    (weakForm tensor.field u u).re =
      ((1/50)*‖u.grad 0‖^2+‖u.grad 1‖^2+‖u.grad 2‖^2)+
        ∑ j : Fin 5, ((squareWeightNumerator j : ℝ)/200)*
          ‖stencilOperator (squareStencil j) (u.grad 0)‖^2 := by
  rw [diagonal_energy,axial_integral_eq_stencilOperators]
  ring

/-- The diagonal retained at every Fourier index, in units of π². -/
def physicalStencilDiagonal (γ₁ γ₂ : ℝ) (r : Index) : ℝ :=
  (2/25)*(r 0 : ℝ)^2+(2*(r 1 : ℝ)+γ₁)^2+(2*(r 2 : ℝ)+γ₂)^2

private theorem physicalStencilDiagonal_hasSum (k : Phase) (γ₁ γ₂ : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) :
    HasSum (fun r => Real.pi^2*physicalStencilDiagonal γ₁ γ₂ r*‖mFourierCoeff u.val r‖^2)
      ((1/50)*‖u.grad 0‖^2+‖u.grad 1‖^2+‖u.grad 2‖^2) := by
  have hs := (((Class49.Transverse.sq_sum (u.grad 0)).mul_left (1/50 : ℝ)).add
    (Class49.Transverse.sq_sum (u.grad 1))).add (Class49.Transverse.sq_sum (u.grad 2))
  apply hs.congr_fun
  intro r
  simp only [u.grad_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,momentum,
    hk₀,hk₁,hk₂,add_zero,physicalStencilDiagonal]
  ring

/-- The normalized axial stencil output. Multiplication by the physical
factor 2π recovers the output on the actual axial derivative. -/
def normalizedStencilOutput (L : List (Index × ℂ)) (f : CellL2) (l : Index) : ℂ :=
  (L.map (fun p => p.2*(((l-p.1) 0 : ℂ)*mFourierCoeff f (l-p.1)))).sum

private theorem axialGrad_coeff (k : Phase) (hk₀ : k 0 = 0) (u : FormVector k) (r : Index) :
    mFourierCoeff (u.grad 0) r =
      ((2*Real.pi : ℝ) : ℂ)*((r 0 : ℂ)*mFourierCoeff u.val r) := by
  rw [u.grad_coeff]
  simp only [momentum,hk₀,add_zero,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat]
  ring

theorem stencilOperator_axialGrad_coefficient (L : List (Index × ℂ)) (k : Phase)
    (hk₀ : k 0 = 0) (u : FormVector k) (l : Index) :
    mFourierCoeff (stencilOperator L (u.grad 0)) l =
      ((2*Real.pi : ℝ) : ℂ)*normalizedStencilOutput L u.val l := by
  rw [stencilOperator_coefficient]
  induction L with
  | nil => simp [normalizedStencilOutput]
  | cons p L ih =>
    simp only [normalizedStencilOutput,List.map_cons,List.sum_cons] at *
    rw [axialGrad_coeff k hk₀,ih]
    ring

/-- Every output of a physical square is included, with its exact source
normalization prior to the finite restriction. -/
theorem stencilOutput_weighted_hasSum (j : Fin 5) (k : Phase) (hk₀ : k 0 = 0)
    (u : FormVector k) :
    HasSum (fun l => Real.pi^2*((squareWeightNumerator j : ℝ)/50)*
        ‖normalizedStencilOutput (squareStencil j) u.val l‖^2)
      (((squareWeightNumerator j : ℝ)/200)*‖stencilOperator (squareStencil j) (u.grad 0)‖^2) := by
  have hs := (Class49.Transverse.sq_sum (stencilOperator (squareStencil j) (u.grad 0))).mul_left
    ((squareWeightNumerator j : ℝ)/200)
  apply hs.congr_fun
  intro l
  rw [stencilOperator_axialGrad_coefficient (squareStencil j) k hk₀]
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

/-- The literal physical form equals the complete diagonal and the
summable normalized stencil outputs at all Fourier labels. -/
theorem weakForm_eq_normalizedStencilOutput (k : Phase) (γ₁ γ₂ : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) :
    (weakForm tensor.field u u).re =
      (∑' r, Real.pi^2*physicalStencilDiagonal γ₁ γ₂ r*‖mFourierCoeff u.val r‖^2)+
        ∑ j : Fin 5, ∑' l, Real.pi^2*((squareWeightNumerator j : ℝ)/50)*
          ‖normalizedStencilOutput (squareStencil j) u.val l‖^2 := by
  rw [weakForm_eq_stencilOperators,(physicalStencilDiagonal_hasSum k γ₁ γ₂ hk₀ hk₁ hk₂ u).tsum_eq]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => (stencilOutput_weighted_hasSum j k hk₀ u).tsum_eq.symm)

/-- Restrict the input arguments of a normalized stencil row to F. -/
def restrictedNormalizedStencilOutput (L : List (Index × ℂ)) (F : Finset Index)
    (f : CellL2) (l : Index) : ℂ :=
  (L.map (fun p =>
    if l-p.1 ∈ F then p.2*(((l-p.1) 0 : ℂ)*mFourierCoeff f (l-p.1)) else 0)).sum

theorem normalizedStencilOutput_eq_restricted (L : List (Index × ℂ)) (F : Finset Index)
    (f : CellL2) (l : Index) (hl : retainStencilOutput L F l) :
    normalizedStencilOutput L f l = restrictedNormalizedStencilOutput L F f l := by
  unfold normalizedStencilOutput restrictedNormalizedStencilOutput
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases h : l-p.1 ∈ F
  · rw [ite_eq_left h]
  · have hz : (l-p.1) 0 = 0 := Classical.byContradiction fun h' => h (hl p hp h')
    rw [ite_eq_right h,hz]
    simp

/-- Dropping all other nonnegative squares gives the lower comparison
while the full exterior diagonal is kept. -/
theorem retainedNormalizedStencilOutput_le_weakForm (k : Phase) (γ₁ γ₂ : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) (F : Finset Index) (O : Fin 5 → Finset Index)
    (hO : ∀ j l, l ∈ O j → retainStencilOutput (squareStencil j) F l) :
    (∑' r, Real.pi^2*physicalStencilDiagonal γ₁ γ₂ r*‖mFourierCoeff u.val r‖^2)+
        ∑ j : Fin 5, ∑ l ∈ O j, Real.pi^2*((squareWeightNumerator j : ℝ)/50)*
          ‖restrictedNormalizedStencilOutput (squareStencil j) F u.val l‖^2 ≤
      (weakForm tensor.field u u).re := by
  rw [weakForm_eq_normalizedStencilOutput k γ₁ γ₂ hk₀ hk₁ hk₂]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  have h := (stencilOutput_weighted_hasSum j k hk₀ u).summable
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun l hl => ?_)))
    (h.sum_le_tsum _ (fun l _ => by positivity))
  rw [normalizedStencilOutput_eq_restricted _ _ _ _ (hO j l hl)]

end PeriodicAcoustic.Class52
