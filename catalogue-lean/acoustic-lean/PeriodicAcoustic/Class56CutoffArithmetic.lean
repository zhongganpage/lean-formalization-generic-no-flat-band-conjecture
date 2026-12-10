import PeriodicAcoustic.Class49
import PeriodicAcoustic.ComplexPhysicalPersistence

/-! The exact Class 56 numerical cutoff and its normalization.
The shell width and all norm allowances are stated in normalized units. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Class56

/-- Half-width of the transverse energy shell, in units of 4π². -/
def shellHalfWidth : ℝ := 20000

def normalizedCutoff : ℝ := 900*shellHalfWidth^4

def physicalScale : ℝ := 4*Real.pi^2

def physicalCutoff : ℝ := physicalScale*normalizedCutoff

theorem physicalScale_pos : 0 < physicalScale := by
  unfold physicalScale
  positivity

theorem normalizedCutoff_eq : normalizedCutoff = 144000000000000000000 := by
  norm_num [normalizedCutoff,shellHalfWidth]

theorem physicalCutoff_eq : physicalCutoff = 4*Real.pi^2*144000000000000000000 := by
  simp only [physicalCutoff,physicalScale,normalizedCutoff_eq]

theorem physicalCutoff_le_iff (E : ℝ) :
    physicalCutoff ≤ E ↔ normalizedCutoff ≤ E/physicalScale :=
  by simpa only [physicalCutoff,mul_comm] using
    (le_div_iff₀ physicalScale_pos (a := normalizedCutoff) (b := E)).symm

theorem contactGeometry_threshold {e : ℝ} (he : normalizedCutoff ≤ e) :
    2*((shellHalfWidth+2)^2+shellHalfWidth) ≤ e := by
  apply le_trans _ he
  norm_num [normalizedCutoff,shellHalfWidth]

/-- The five contact regions have a combined upper bound strictly below
the area of the normalized phase square. -/
theorem fiveContactArea_bound_lt_one {e : ℝ} (he : normalizedCutoff ≤ e) :
    20*Real.sqrt 2*shellHalfWidth^2/Real.sqrt e < 1 := by
  have he0 : 0 < e := (by norm_num [normalizedCutoff,shellHalfWidth] : 0 < normalizedCutoff).trans_le he
  apply (div_lt_iff₀ (Real.sqrt_pos.2 he0)).mpr
  rw [one_mul]
  apply (sq_lt_sq₀ (by unfold shellHalfWidth; positivity) (Real.sqrt_nonneg e)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt he0.le]
  apply lt_of_lt_of_le _ he
  norm_num [normalizedCutoff,shellHalfWidth]

/-- The numerical remainder in the original nilpotent-factor comparison. -/
theorem sourceFactor_error_lt_one : 13*602*(12/5:ℝ)/shellHalfWidth < 1 := by
  norm_num [shellHalfWidth]

/-- The existing square-absorption test fits the same stated cutoff. -/
theorem squareAbsorption_error_lt_one :
    5*(12/5:ℝ)^2*(602/shellHalfWidth) < 1 := by
  norm_num [shellHalfWidth]

/-- The normalized comparison phase has the fixed complex axial component
π+iπ and real transverse phase scaled from β. -/
def comparisonPhase (β : Fin 2 → ℝ) : Fin 3 → ℂ :=
  ![(Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I,
    (2*Real.pi*β 0 : ℝ), (2*Real.pi*β 1 : ℝ)]

/-- Divide the physical pencil by 4π² while replacing E by 4π²e. -/
def normalizedPencil (e : ℝ) (β : Fin 2 → ℝ) : formGraph 0 →L[ℂ] formGraph 0 :=
  ((physicalScale : ℂ)⁻¹) • complexFormPencil Class49.tensor.field Class49.tensor.boundedField
    (physicalScale*e) (comparisonPhase β)

theorem normalizedPencil_injective_iff (e : ℝ) (β : Fin 2 → ℝ) :
    Function.Injective (normalizedPencil e β) ↔
      Function.Injective (complexFormPencil Class49.tensor.field Class49.tensor.boundedField
        (physicalScale*e) (comparisonPhase β)) := by
  let T := complexFormPencil Class49.tensor.field Class49.tensor.boundedField
    (physicalScale*e) (comparisonPhase β)
  have hscale : ((physicalScale:ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr physicalScale_pos.ne')
  constructor
  · intro h x y hxy
    apply h
    change (physicalScale:ℂ)⁻¹ • T x = (physicalScale:ℂ)⁻¹ • T y
    rw [hxy]
  · intro h x y hxy
    apply h
    change (physicalScale:ℂ)⁻¹ • T x = (physicalScale:ℂ)⁻¹ • T y at hxy
    have h' := congrArg (fun v : formGraph 0 => (((physicalScale:ℂ)⁻¹)⁻¹) • v) hxy
    simpa only [smul_smul,inv_mul_cancel₀ hscale,one_smul] using h'

theorem not_flat_of_normalizedPencil_injective (e : ℝ) (β : Fin 2 → ℝ)
    (hi : Function.Injective (normalizedPencil e β)) :
    ¬ Flat Class49.tensor.field (physicalScale*e) :=
  not_flat_of_complex_injective _ _ (1/50) (by norm_num) Class49.elliptic _ _
    ((normalizedPencil_injective_iff e β).mp hi)

/-- An injective normalized complex witness at each stated energy gives
the literal physical interval in Class 56. -/
theorem noFlatOn_explicitCutoff_of_normalized_witnesses
    (h : ∀ e : ℝ, normalizedCutoff ≤ e → ∃ β : Fin 2 → ℝ,
      Function.Injective (normalizedPencil e β)) :
    NoFlatOn Class49.tensor.field (Ici physicalCutoff) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  change physicalCutoff ≤ E at hE
  obtain ⟨β,hβ⟩ := h (E/physicalScale) ((physicalCutoff_le_iff E).mp hE)
  have hscale : physicalScale*(E/physicalScale) = E := by
    simpa only [mul_comm] using div_mul_cancel₀ E physicalScale_pos.ne'
  rw [← hscale]
  exact not_flat_of_normalizedPencil_injective (E/physicalScale) β hβ

end PeriodicAcoustic.Class56
