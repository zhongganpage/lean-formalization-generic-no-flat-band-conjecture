import PeriodicAcoustic.Class60AnisotropicShell
import PeriodicAcoustic.PhysicalCompactGapPanel
import PeriodicAcoustic.RelativeSpectrumPerturbation
import PeriodicAcoustic.SmoothScalarConductivity

/-! The fixed low-energy phase panel persists for nearby matched
tensors, including transverse and axial coefficients with new modes. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class60

def matchedField (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ : ℝ) : Field :=
  fun x => Fin.cases (Fin.cases (α x) (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => (1+γ*α x)*C i j))

theorem matchedField_symmetric (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) (γ : ℝ) :
    ∀ x i j, matchedField α C γ x i j = matchedField α C γ x j i := by
  intro x i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · change (1+γ*α x)*C i j = (1+γ*α x)*C j i
    rw [hC i j]

theorem matchedField_bounded (α : Cell → ℝ) (hα : Continuous α) (C : Fin 2 → Fin 2 → ℝ) (γ : ℝ) :
    BoundedField (matchedField α C γ) := by
  apply continuous_boundedField
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact hα
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_const.add (continuous_const.mul hα)).mul continuous_const

theorem matchedField_matrixValue (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (x : Cell) (v : Fin 3 → ℝ) :
    Inertia.matrixValue (matchedField α C γ) x v =
      α x * v 0^2 + (1+γ*α x)*transverseBilinear C (fun i => v i.succ) (fun i => v i.succ) := by
  unfold Inertia.matrixValue transverseBilinear
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,matchedField,Fin.cases_zero,Fin.cases_succ,
    show (Fin.succ (0 : Fin 1)) = 1 from rfl]
  ring

/-- Exact pointwise relative form order with no Fourier support
assumption on the perturbation. -/
theorem matchedField_relativeOrder
    (α₀ α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ η : ℝ)
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hα : ∀ x, 0 ≤ α x)
    (hAxial : ∀ x, |α x-α₀ x| ≤ η*α₀ x) (hTransverse : ∀ x, γ*α x ≤ η)
    (hC : ∀ y, 0 ≤ transverseBilinear C y y) :
    Inertia.RelativeOrder (matchedField α₀ C 0) (matchedField α C γ) η := by
  intro x v
  let T := transverseBilinear C (fun i => v i.succ) (fun i => v i.succ)
  have hT : 0 ≤ T := hC _
  have hAbs := abs_le.mp (hAxial x)
  have hAxL : (1-η)*α₀ x ≤ α x := by linarith only [hAbs.1]
  have hAxU : α x ≤ (1+η)*α₀ x := by linarith only [hAbs.2]
  have hTransL : 1-η ≤ 1+γ*α x := by
    linarith only [hη,mul_nonneg hγ (hα x)]
  have hTransU : 1+γ*α x ≤ 1+η := add_le_add_right (hTransverse x) 1
  rw [matchedField_matrixValue,matchedField_matrixValue]
  simp only [zero_mul,add_zero,one_mul]
  change (1-η)*(α₀ x*v 0^2+T) ≤ α x*v 0^2+(1+γ*α x)*T ∧
    α x*v 0^2+(1+γ*α x)*T ≤ (1+η)*(α₀ x*v 0^2+T)
  constructor
  · rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hAxL (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hTransL hT)
  · rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hAxU (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hTransU hT)

/-- The same finite reference phases omit every energy in the fixed
compact window for one joint neighborhood of the two matching inputs. -/
theorem exists_matchedField_noFlatOn_compact_window
    (α₀ : Cell → ℝ) (hα₀ : Continuous α₀) (C : Fin 2 → Fin 2 → ℝ)
    (hCs : ∀ i j, C i j = C j i) (hC : ∀ y, 0 ≤ transverseBilinear C y y)
    (a M U : ℝ) (ha : 0 < a) (hM : 0 < M) (hU : 0 ≤ U)
    (hLower : ∀ x, a ≤ α₀ x) (hUpper : ∀ x, α₀ x ≤ M)
    (hEll : RealElliptic (matchedField α₀ C 0) a)
    (hNoFlat : NoFlatOn (matchedField α₀ C 0) (Icc 0 U)) :
    ∃ ε > 0, ∃ γ₀ > 0, ∃ P : Finset Phase,
      ∀ (α : Cell → ℝ) (_ : Continuous α), (∀ x, |α x-α₀ x| ≤ ε) →
        ∀ γ ∈ Icc 0 γ₀, ∀ E ∈ Icc 0 U, ∃ k ∈ P, ¬ Present (matchedField α C γ) k E := by
  let A := matchedField α₀ C 0
  let hA := matchedField_bounded α₀ hα₀ C 0
  let hsA := matchedField_symmetric α₀ C hCs 0
  obtain ⟨P,g,hg,hPanel⟩ :=
    (noFlatOn_iff_finite_spectral_gap_panel_on_compact A hA hsA a ha hEll isCompact_Icc).mp hNoFlat
  let η := (g/(U+g))/2
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηSmall : η < g/(U+g) :=
    div_lt_self (show 0 < g/(U+g) by positivity) (by norm_num)
  let ε := min 1 (min (a/2) (η*a/2))
  let γ₀ := η/(2*(M+1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hγ₀ : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hε₂ : ε ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₃ : ε ≤ η*a/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,γ₀,hγ₀,P,fun α hα hClose γ hγ => ?_⟩
  have hα₁ (x : Cell) : 0 ≤ α x := by
    have h := (abs_le.mp (hClose x)).1
    linarith only [ha,h,hLower x,hε₂]
  have hα₂ (x : Cell) : α x ≤ M+1 := by
    have h := (abs_le.mp (hClose x)).2
    linarith only [h,hUpper x,hε₁]
  have hAxial (x : Cell) : |α x-α₀ x| ≤ η*α₀ x := by
    refine (hClose x).trans (hε₃.trans ?_)
    have h := mul_le_mul_of_nonneg_left (hLower x) hη.le
    linarith only [h,mul_pos hη ha]
  have hTransverse (x : Cell) : γ*α x ≤ η := by
    have hγ₂ := (le_div_iff₀ (by positivity : 0 < 2*(M+1))).mp hγ.2
    have h := mul_le_mul_of_nonneg_left (hα₂ x) hγ.1
    linarith only [hγ₂,h,hη]
  exact finite_panel_omission_of_relative_spectral_gap A (matchedField α C γ)
    hA (matchedField_bounded α hα C γ) hsA (matchedField_symmetric α C hCs γ)
    a ha hEll hg hη.le (matchedField_relativeOrder α₀ α C γ η hγ.1 hη.le hα₁ hAxial hTransverse hC)
    hηSmall P hPanel

end PeriodicAcoustic.Class66
