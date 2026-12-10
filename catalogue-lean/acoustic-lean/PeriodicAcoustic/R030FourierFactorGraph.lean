import PeriodicAcoustic.R030ClosedFactorResolvent
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The densely defined closed first-order Fourier graph with a bounded perturbation. -/

noncomputable section

open Filter
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.Remark030

abbrev FourierL2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

variable {ι : Type*}

private def modeDiagonal (d : ι → ℂ) (x : FourierL2 ι) : ι → ℂ := fun i => d i * x i

private def modeDiagonalDomain (d : ι → ℂ) : Submodule ℂ (FourierL2 ι) where
  carrier := {x | Memℓp (modeDiagonal d x) 2}
  zero_mem' := by
    have h : modeDiagonal d (0 : FourierL2 ι) = 0 := by funext i; simp [modeDiagonal]
    change Memℓp (modeDiagonal d 0) 2
    rw [h]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    have he : modeDiagonal d (x+y) = modeDiagonal d x + modeDiagonal d y := by
      funext i
      simp [modeDiagonal, mul_add]
    change Memℓp (modeDiagonal d (x+y)) 2
    rw [he]
    exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    have he : modeDiagonal d (c • x) = c • modeDiagonal d x := by
      funext i
      simp [modeDiagonal, smul_eq_mul, mul_left_comm]
    change Memℓp (modeDiagonal d (c • x)) 2
    rw [he]
    exact hx.const_smul c

private def modeDiagonalMap (d : ι → ℂ) : modeDiagonalDomain d →ₗ[ℂ] FourierL2 ι where
  toFun x := ⟨modeDiagonal d x, x.property⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    change d i * (x.val i + y.val i) = d i * x.val i + d i * y.val i
    exact mul_add ..
  map_smul' c x := by
    apply Subtype.ext
    funext i
    simp [modeDiagonal, smul_eq_mul, mul_left_comm]

/-- A possibly unbounded Fourier multiplier plus a bounded operator. -/
def fourierFactor (d : ι → ℂ) (B : FourierL2 ι →L[ℂ] FourierL2 ι) :
    FourierL2 ι →ₗ.[ℂ] FourierL2 ι where
  domain := modeDiagonalDomain d
  toFun := modeDiagonalMap d + B.toLinearMap.comp (modeDiagonalDomain d).subtype

theorem fourierFactor_mem_graph_iff (d : ι → ℂ) (B : FourierL2 ι →L[ℂ] FourierL2 ι)
    (x y : FourierL2 ι) :
    (x,y) ∈ (fourierFactor d B).graph ↔ ∀ i, y i = d i * x i + (B x) i := by
  constructor
  · intro h
    obtain ⟨u,hu,hy⟩ := (LinearPMap.mem_graph_iff _).mp h
    intro i
    have he := congrArg (fun a : FourierL2 ι => a i) hy
    change d i * u.val i + (B u.val) i = y i at he
    rw [hu] at he
    exact he.symm
  · intro h
    have hy : (fun i => (y-B x) i) = modeDiagonal d x := by
      funext i
      change y i - (B x) i = d i * x i
      rw [h i, add_sub_cancel_right]
    have hmem : Memℓp (modeDiagonal d x) 2 := hy ▸ lp.memℓp (y-B x)
    let u : (fourierFactor d B).domain := ⟨x,hmem⟩
    refine (LinearPMap.mem_graph_iff _).mpr ⟨u,rfl,?_⟩
    apply Subtype.ext
    funext i
    exact (h i).symm

theorem fourierFactor_closed (d : ι → ℂ) (B : FourierL2 ι →L[ℂ] FourierL2 ι) :
    IsClosed ((fourierFactor d B).graph : Set (FourierL2 ι × FourierL2 ι)) := by
  have he : ((fourierFactor d B).graph : Set (FourierL2 ι × FourierL2 ι)) =
      ⋂ i, {z | z.2 i = d i * z.1 i + (B z.1) i} := by
    ext z
    simp only [Set.mem_iInter]
    exact fourierFactor_mem_graph_iff d B z.1 z.2
  rw [he]
  apply isClosed_iInter
  intro i
  let L := lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i
  exact isClosed_eq (L.continuous.comp continuous_snd)
    ((continuous_const.mul (L.continuous.comp continuous_fst)).add
      (L.continuous.comp (B.continuous.comp continuous_fst)))

theorem fourierFactor_dense (d : ι → ℂ) (B : FourierL2 ι →L[ℂ] FourierL2 ι) :
    Dense ((fourierFactor d B).domain : Set (FourierL2 ι)) := by
  classical
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) ?_
  refine Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_
  have he : modeDiagonal d (lp.single (E := fun _ : ι => ℂ) 2 i (x i)) = (fun j => lp.single (E := fun _ : ι => ℂ) 2 i (d i * x i) j) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [modeDiagonal]
    · simp [modeDiagonal, lp.single_apply, h]
  change Memℓp (modeDiagonal d (lp.single (E := fun _ : ι => ℂ) 2 i (x i))) 2
  rw [he]
  exact lp.memℓp (lp.single (E := fun _ : ι => ℂ) 2 i (d i * x i))

/-- For every real Bloch phase the free chiral symbol is diagonal on the
two-channel Fourier Hilbert space. -/
def chiralFourierSymbol (k : Fin 2 → ℝ) (i : (Fin 2 → ℤ) × Fin 2) : ℂ :=
  (2 * Real.pi * (i.1 0 : ℝ) + k 0 : ℝ) +
    Complex.I * (2 * Real.pi * (i.1 1 : ℝ) + k 1 : ℝ)

end PeriodicAcoustic.Remark030
