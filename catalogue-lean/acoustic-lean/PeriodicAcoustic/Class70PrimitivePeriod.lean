import PeriodicAcoustic.Class35ShortCellFibre
import PeriodicAcoustic.Class70LayeredShapeAlgebra

/-! The exact primitive-cell rescaling and simultaneous omission of
all characters on the physical long-period graph. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem shortCellPhase_zeroSlope_affine (m : ℕ) (j : Fin m)
    (β : Fin 2 → ℝ) (s : ℝ) :
    shortCellLinkedPhase m j β 0 s = shortCellLinkedPhase m j β 0 0 +
      s • Fin.cases ((m : ℝ)⁻¹) (fun _ : Fin 2 => (0 : ℝ)) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [shortCellLinkedPhase, linkedPhase, div_eq_mul_inv, add_mul]
    ring
  · simp [shortCellLinkedPhase, linkedPhase]

private theorem shortCellPhase_zeroSlope_hits (m : ℕ) (hm : 0 < m) (j : Fin m)
    (k : Phase) :
    shortCellLinkedPhase m j (Fin.tail k) 0 ((m : ℝ)*k 0-2*Real.pi*(j.val : ℝ)) = k := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [shortCellLinkedPhase,linkedPhase,mul_div_cancel_left₀ _ hm']
  · simp [shortCellLinkedPhase,linkedPhase,Fin.tail]

/-- A primitive-cell omission at one phase supplies an omission in
every character of the long-period cell at a common physical phase. -/
theorem noFlatOn_axialCover_of_primitive (m : ℕ) (hm : 0 < m)
    (A : Field) (hA : ∀ i j, Continuous fun x => A x i j)
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic (shortCellScaledField m A) a)
    (I : Set ℝ) (hShort : NoFlatOn (shortCellScaledField m A) I) :
    NoFlatOn (fun x => A (axialCoverCell m x)) I := by
  intro E hE
  obtain ⟨k,hk⟩ := hShort E hE
  let β := Fin.tail k
  let K := fun j : Fin m => shortCellLinkedPhase m j β 0 0
  let D : Phase := Fin.cases ((m : ℝ)⁻¹) (fun _ : Fin 2 => (0 : ℝ))
  have hBound : BoundedField (shortCellScaledField m A) :=
    continuous_boundedField (fun i j => continuous_const.mul (hA i j))
  have hEach (j : Fin m) : ∃ s : ℝ, ¬Present (shortCellScaledField m A) (K j+s • D) E := by
    let s := (m : ℝ)*k 0-2*Real.pi*(j.val : ℝ)
    refine ⟨s,?_⟩
    change ¬Present (shortCellScaledField m A) (shortCellLinkedPhase m j β 0 0+s • D) E
    rw [← shortCellPhase_zeroSlope_affine m j β s,shortCellPhase_zeroSlope_hits m hm j k]
    exact hk
  obtain ⟨s,hs⟩ := exists_common_line_parameter_of_omitted (fun _ : Fin m => shortCellScaledField m A)
    (fun _ => hBound) (fun _ => a) (fun _ => ha) (fun _ => hEll) E K (fun _ => D) hEach
  refine ⟨linkedPhase β 0 s,fun hp => ?_⟩
  obtain ⟨j,hj⟩ := (present_axialCover_iff_shortCell m hm A hA β 0 s E).mp hp
  rw [shortCellPhase_zeroSlope_affine m j β s] at hj
  exact hs j hj

def primitiveMatchedField (N : ℕ) (α : Cell → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) : Field :=
  fun x => layeredBlock (α x) 0 (fun i j => (1+(N : ℝ)^2*α x)*G (x 0) i j)

def primitiveNormalizedField (N : ℕ) (α : Cell → ℝ)
    (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ) : Field :=
  fun x => layeredBlock (1-(1+(N : ℝ)^2*α x)⁻¹) 0 (G (x 0))

/-- The literal rescaled primitive principal tensor is the normalized
layered block times the common positive matching factor. -/
theorem shortCellScaledField_primitiveMatched (N : ℕ) (α : Cell → ℝ)
    (hα : ∀ x, 0 < α x) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (x : Cell) (i j : Fin 3) :
    shortCellScaledField N (primitiveMatchedField N α G) x i j =
      primitiveNormalizedField N α G x i j*(1+(N : ℝ)^2*α x) := by
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · change (N : ℝ)*(N : ℝ)*α x =
      (1-(1+(N : ℝ)^2*α x)⁻¹)*(1+(N : ℝ)^2*α x)
    have hq : 0 < 1+(N : ℝ)^2*α x := by
      have hx := hα x
      positivity
    rw [← primitive_matched_axial_eq N (α x) (hα x),
      div_mul_cancel₀ _ hq.ne']
    ring
  · simp [shortCellScaledField,shortCellScale,primitiveMatchedField,primitiveNormalizedField,layeredBlock]
  · simp [shortCellScaledField,shortCellScale,primitiveMatchedField,primitiveNormalizedField,layeredBlock]
  · simp [shortCellScaledField,shortCellScale,primitiveMatchedField,primitiveNormalizedField,layeredBlock,
      mul_comm]

end PeriodicAcoustic.Class70
