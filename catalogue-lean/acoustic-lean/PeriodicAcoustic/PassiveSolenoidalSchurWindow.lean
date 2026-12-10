import PeriodicAcoustic.PassiveSchurComparison
import PeriodicAcoustic.PassiveSolenoidalWindow

/-! A uniform passive Schur floor supplies an explicit weighted no-flat
window. The active phase exclusions are given as a separate hypothesis. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem pairing_equiv_quadratic {ι : Type*} [Fintype ι] (e : ι ≃ Fin 3)
    (A : Field) (x : Cell) (z : Fin 3 → ℂ) :
    realMatrixComplexQuadratic (fun i j => A x (e i) (e j)) (fun i => z (e i)) =
      (pairing A x z z).re := by
  unfold realMatrixComplexQuadratic pairing
  congr 1
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Pi.star_apply,
    Complex.star_def,RCLike.inner_apply']
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  change conj (z (e i)) * (((A x (e i) (e j) : ℝ) : ℂ) * z (e j)) = _
  ring

/-- The pointwise Schur lower bound on passive coordinates gives the physical
form bound needed by the passive-mean window. -/
theorem pairing_passive_floor_of_schur {r p : Type*} [Fintype r] [Fintype p] [DecidableEq r]
    (A : Field) (P : Finset (Fin 3)) (e : r ⊕ p ≃ Fin 3)
    (hP : P = Finset.univ.image (fun j : p => e (Sum.inr j)))
    (A₀ : Cell → Matrix r r ℝ) (B : Cell → Matrix p r ℝ) (G : Cell → Matrix p p ℝ)
    (hblock : ∀ x i j, A x (e i) (e j) = Matrix.fromBlocks (A₀ x) (B x)ᵀ (B x) (G x) i j)
    (hA₀ : ∀ x, (A₀ x).PosDef) {a : ℝ}
    (hSchur : ∀ x (y : p → ℝ),
      a*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((passiveSchurComplement (A₀ x) (B x) (G x)) *ᵥ y))
    (x : Cell) (z : Fin 3 → ℂ) : a * ∑ j ∈ P, ‖z j‖^2 ≤ (pairing A x z z).re := by
  let v (i : r) := z (e (Sum.inl i))
  let w (j : p) := z (e (Sum.inr j))
  have hsplit : v ⊕ᵥ w = fun i => z (e i) := by
    funext i
    cases i <;> rfl
  have hform := complexSchur_quadratic_lower (A₀ x) (B x) (G x) (hA₀ x) v w
  have hmat : (fun i j => A x (e i) (e j)) = Matrix.fromBlocks (A₀ x) (B x)ᵀ (B x) (G x) := by
    funext i j
    exact hblock x i j
  rw [hsplit,← hmat,pairing_equiv_quadratic] at hform
  apply le_trans ?_ hform
  rw [realMatrixComplexQuadratic_split,hP,Finset.sum_image (fun j _ k _ h => Sum.inr.inj (e.injective h))]
  have hr := hSchur x (fun i => (w i).re)
  have hi := hSchur x (fun i => (w i).im)
  have hnorm (ζ : ℂ) : ‖ζ‖^2 = ζ.re*ζ.re+ζ.im*ζ.im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  change a * ∑ j, ‖w j‖^2 ≤ _
  simpa only [dotProduct,hnorm,Finset.sum_add_distrib,mul_add] using add_le_add hr hi

/-- Strict uniform Schur positivity on the passive complement transfers any
active phase exclusion to the whole weighted physical Bloch fibre. -/
theorem TrigTensor.noFlatOn_weighted_passiveSchur_window
    {r p : Type*} [Fintype r] [Fintype p] [DecidableEq r]
    {A : TrigTensor} {P : Finset (Fin 3)} (hA : A.PassiveSolenoidalData P)
    (e : r ⊕ p ≃ Fin 3) (hP : P = Finset.univ.image (fun j : p => e (Sum.inr j)))
    (A₀ : Cell → Matrix r r ℝ) (B : Cell → Matrix p r ℝ) (G : Cell → Matrix p p ℝ)
    (hblock : ∀ x i j,
      A.field x (e i) (e j) = Matrix.fromBlocks (A₀ x) (B x)ᵀ (B x) (G x) i j)
    (hA₀ : ∀ x, (A₀ x).PosDef) {a : ℝ} (ha : 0 ≤ a)
    (hSchur : ∀ x (y : p → ℝ),
      a*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((passiveSchurComplement (A₀ x) (B x) (G x)) *ᵥ y))
    (W M : CellL2 →L[ℂ] CellL2)
    (hW : ∀ f, passiveMeanL2 P (W f) = W (passiveMeanL2 P f))
    (hM : ∀ f, passiveMeanL2 P (M f) = M (passiveMeanL2 P f))
    (I : Set ℝ) (d : ℝ → ℝ)
    (hzero : ∀ E ∈ I, ∀ f, d E*‖f‖^2 ≤ (inner ℂ f (W f) - (E : ℂ)*inner ℂ f (M f)).re)
    (hstrict : ∀ E ∈ I, 0 < a*(2*Real.pi)^2+d E)
    (hactive : ∀ E ∈ I, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentOnPassiveMean A.field W M P k E) :
    ∀ E ∈ I, ∃ k : Phase, (∀ j ∈ P, k j = 0) ∧
      ¬ PresentWithPotentialAndMass A.field W M k E := by
  intro E hE
  obtain ⟨k,hk,homit⟩ := hactive E hE
  refine ⟨k,hk,fun h => homit ?_⟩
  exact (A.presentWithPotentialAndMass_iff_passiveMean_of_floor hA hk W M E hW hM ha
    (pairing_passive_floor_of_schur A.field P e hP A₀ B G hblock hA₀ hSchur)
    (hzero E hE) (hstrict E hE)).mp h

/-- A potential floor `b` and upper mass bound `ρmax` give the usual constant
zero-order floor `b-Eρmax` at a nonnegative energy. -/
theorem weightedPassiveZeroOrderFloor {V M : CellL2 →L[ℂ] CellL2} {b ρmax E : ℝ}
    (hE : 0 ≤ E) (hV : ∀ f, b*‖f‖^2 ≤ (inner ℂ f (V f)).re)
    (hM : ∀ f, (inner ℂ f (M f)).re ≤ ρmax*‖f‖^2)
    (f : CellL2) : (b-E*ρmax)*‖f‖^2 ≤ (inner ℂ f (V f) - (E : ℂ)*inner ℂ f (M f)).re := by
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    sub_mul,mul_assoc]
  exact sub_le_sub (hV f) (mul_le_mul_of_nonneg_left (hM f) hE)

end PeriodicAcoustic
