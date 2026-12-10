import PeriodicAcoustic.Class43FibreSpectralShell
import Mathlib.Tactic

/-! Physical time reversal for the real weak fibre and the exact
full-energy projection overlap at the opposite phase. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.R158

attribute [local instance] circleHaarMeasureSpace

/-- Pointwise conjugation on the complex L² space, as a real-linear map. -/
def cellConj : CellL2 →L[ℝ] CellL2 :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure Cell)

theorem cellConj_ae (f : CellL2) :
    ∀ᵐ x : Cell ∂volume, cellConj f x = conj (f x) := by
  have h := Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) f
  filter_upwards [h] with x hx
  exact hx

theorem cellConj_involutive (f : CellL2) : cellConj (cellConj f) = f := by
  apply Lp.ext
  filter_upwards [cellConj_ae (cellConj f),cellConj_ae f] with x h1 h2
  rw [h1,h2,Complex.conj_conj]

theorem cellConj_inner (f g : CellL2) :
    inner ℂ (cellConj f) (cellConj g) = conj (inner ℂ f g) := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [cellConj_ae f,cellConj_ae g] with x hf hg
  simp only [hf,hg,RCLike.inner_apply',map_mul,Complex.conj_conj]

theorem cellConj_norm (f : CellL2) : ‖cellConj f‖ = ‖f‖ := by
  have hsq : ‖cellConj f‖^2 = ‖f‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ),cellConj_inner]
    rfl
  have hprod : (‖cellConj f‖-‖f‖)*(‖cellConj f‖+‖f‖) = 0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hprod with h | h <;> linarith [norm_nonneg (cellConj f),norm_nonneg f]

theorem cellConj_fourierCoeff (f : CellL2) (n : Index) :
    mFourierCoeff (cellConj f) n = conj (mFourierCoeff f (-n)) := by
  unfold mFourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [cellConj_ae f] with x hx
  simp only [hx,smul_eq_mul,neg_neg,map_mul,← mFourier_neg]

private theorem momentum_opposite (k : Phase) (n : Index) (j : Fin 3) :
    momentum (-k) n j = -momentum k (-n) j := by
  simp only [momentum,Pi.neg_apply,Int.cast_neg]
  ring

/-- Conjugation reverses the real phase and the shifted Fourier momentum. -/
def conjFormVectorAt {k l : Phase} (hl : l = -k) (u : FormVector k) : FormVector l where
  val := cellConj u.val
  grad j := -cellConj (u.grad j)
  grad_coeff := by
    subst l
    intro j n
    rw [← coefficientCLM_apply,map_neg,coefficientCLM_apply,cellConj_fourierCoeff,
      cellConj_fourierCoeff,u.grad_coeff,map_mul,Complex.conj_ofReal,momentum_opposite,
      Complex.ofReal_neg,neg_mul]

def conjFormVector {k : Phase} (u : FormVector k) : FormVector (-k) := conjFormVectorAt rfl u

private theorem formVector_eq {k : Phase} {u v : FormVector k}
    (hval : u.val = v.val) (hgrad : u.grad = v.grad) : u = v := by
  cases u
  cases v
  cases hval
  cases hgrad
  rfl

private theorem conjFormVectorAt_twice {k : Phase} (u : FormVector (-k)) :
    conjFormVector (conjFormVectorAt (neg_neg k).symm u) = u := by
  apply formVector_eq
  · exact cellConj_involutive u.val
  · funext j
    change -cellConj (-cellConj (u.grad j)) = u.grad j
    rw [map_neg,neg_neg,cellConj_involutive]

theorem weakForm_conjFormVectorAt (A : Field) {k l : Phase} (hl : l = -k) (u v : FormVector k) :
    weakForm A (conjFormVectorAt hl v) (conjFormVectorAt hl u) = conj (weakForm A v u) := by
  have hgrad (w : FormVector k) (j : Fin 3) :
      ∀ᵐ x : Cell ∂volume, (conjFormVectorAt hl w).grad j x = -conj (w.grad j x) := by
    filter_upwards [Lp.coeFn_neg (cellConj (w.grad j)),cellConj_ae (w.grad j)] with x h1 h2
    change (-cellConj (w.grad j)) x = _
    rw [h1,Pi.neg_apply,h2]
  have hgrad' (w : FormVector k) :
      ∀ᵐ x : Cell ∂volume, ∀ j : Fin 3, (conjFormVectorAt hl w).grad j x = -conj (w.grad j x) := by
    have h := (eventually_all_finset (Finset.univ : Finset (Fin 3))).mpr (fun j _ => hgrad w j)
    filter_upwards [h] with x hx j
    exact hx j (Finset.mem_univ j)
  unfold weakForm
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [hgrad' u,hgrad' v] with x hu hv
  simp only [pairing,hu,hv,map_sum,map_mul,Complex.conj_ofReal,RCLike.inner_apply',
    map_neg,Complex.conj_conj,neg_mul_neg]

theorem weakForm_conjFormVector (A : Field) {k : Phase} (u v : FormVector k) :
    weakForm A (conjFormVector v) (conjFormVector u) = conj (weakForm A v u) :=
  weakForm_conjFormVectorAt A rfl u v

theorem conjugate_weak_equation {A : Field} {k : Phase} {u : FormVector k} {y : CellL2}
    (hu : ∀ v : FormVector k, weakForm A v u = inner ℂ v.val y) :
    ∀ v : FormVector (-k), weakForm A v (conjFormVector u) = inner ℂ v.val (cellConj y) := by
  intro v
  let w := conjFormVectorAt (neg_neg k).symm v
  have hv : conjFormVector w = v := conjFormVectorAt_twice v
  rw [← hv,weakForm_conjFormVector,hu]
  exact (cellConj_inner w.val y).symm

theorem conjugate_realFibre_graph (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (x y : CellL2)
    (h : (x,y) ∈ (realFibreOperator A hA a ha hell k).graph) :
    (cellConj x,cellConj y) ∈ (realFibreOperator A hA a ha hell (-k)).graph := by
  obtain ⟨u,hu,hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k x y).mp h
  apply (realFibreOperator_mem_graph_iff_weak A hA a ha hell (-k) _ _).mpr
  exact ⟨conjFormVector u,congrArg cellConj hu,conjugate_weak_equation hw⟩

theorem opposite_eigenspace_conjugation (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (E : ℝ) (x : CellL2) :
    cellConj x ∈ (fibreEigenTest A hA a ha hell E (-k)).ker ↔
      x ∈ (fibreEigenTest A hA a ha hell E k).ker := by
  have hRealSmul (v : CellL2) : cellConj ((E : ℂ) • v) = (E : ℂ) • cellConj v := by
    exact map_smul cellConj E v
  have hOne {j : Phase} {v : CellL2} (hv : v ∈ (fibreEigenTest A hA a ha hell E j).ker) :
      cellConj v ∈ (fibreEigenTest A hA a ha hell E (-j)).ker := by
    apply (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E (-j) _).mpr
    rw [← hRealSmul]
    apply conjugate_realFibre_graph
    exact (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E j _).mp hv
  refine ⟨fun h => ?_,hOne⟩
  simpa only [neg_neg,cellConj_involutive] using hOne h

theorem integral_square_eq_inner_conjugate (x : CellL2) :
    (∫ t : Cell, (x t)^2) = inner ℂ (cellConj x) x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cellConj_ae x] with t ht
  simp only [ht,RCLike.inner_apply',Complex.conj_conj,pow_two]

/-- Exact projection onto the full weak eigenspace at the marked energy. -/
def fullEnergyProjection (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (E : ℝ) : CellL2 →L[ℂ] CellL2 :=
  (fibreEigenTest A hA a ha hell E k).ker.starProjection

/-- The square integral of a normalized eigenvector is bounded by its
full opposite-phase E-projection. -/
theorem integral_square_norm_sq_le_opposite_projection (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (E : ℝ) (x : CellL2)
    (hx : x ∈ (fibreEigenTest A hA a ha hell E k).ker) (hxNorm : ‖x‖ = 1) :
    ‖∫ t : Cell, (x t)^2‖^2 ≤ ‖fullEnergyProjection A hA a ha hell (-k) E x‖^2 := by
  let S := (fibreEigenTest A hA a ha hell E (-k)).ker
  have hm : cellConj x ∈ S := (opposite_eigenspace_conjugation A hA a ha hell k E x).mpr hx
  have hP := S.inner_starProjection_left_eq_right (cellConj x) x
  rw [S.starProjection_eq_self_iff.mpr hm] at hP
  rw [integral_square_eq_inner_conjugate,hP]
  have hb := norm_inner_le_norm (𝕜 := ℂ) (cellConj x) (S.starProjection x)
  rw [cellConj_norm,hxNorm,one_mul] at hb
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem singleton_realFibreSpectralShell_eq_fullEnergy (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (hs : ∀ t i j, A t i j = A t j i)
    (k : Phase) (E : ℝ) :
    Class43.realFibreSpectralShell A hA a ha hell hs k E E =
      (fibreEigenTest A hA a ha hell E k).ker := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ Class43.realFibreSpectralShell A hA a ha hell hs k (E-0) (E+0) := by
      simpa only [sub_zero,add_zero] using hx
    obtain ⟨y,hy,hres⟩ := Class43.realFibreSpectralShell_centeredResidual A hA a ha hell hs k
      E 0 le_rfl hx'
    have hzero : y = (E : ℂ) • x := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [zero_mul] using hres) (norm_nonneg _)
    apply (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E k x).mpr
    rwa [hzero] at hy
  · intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    · have hp : Present A k E := (present_iff_fibreEigenTest A hA a ha hell E k).mpr ⟨x,h0,hx⟩
      exact Class43.fibreEigenTest_ker_le_realFibreSpectralShell A hA a ha hell hs k E E
        ⟨le_rfl,le_rfl⟩ hp hx

private theorem starProjection_eq_of_eq (S T : Submodule ℂ CellL2)
    [S.HasOrthogonalProjection] [T.HasOrthogonalProjection] (h : S = T) :
    S.starProjection = T.starProjection := by
  subst T
  rfl

theorem singleton_realFibreSpectralShellProjection_eq_fullEnergy (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (hs : ∀ t i j, A t i j = A t j i)
    (k : Phase) (E : ℝ) :
    Class43.realFibreSpectralShellProjection A hA a ha hell hs k E E =
      fullEnergyProjection A hA a ha hell k E :=
  starProjection_eq_of_eq _ _ (singleton_realFibreSpectralShell_eq_fullEnergy A hA a ha hell hs k E)

theorem integral_square_norm_sq_le_opposite_shell (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (hs : ∀ t i j, A t i j = A t j i)
    (k : Phase) (E : ℝ) (u : FormVector k) (huNorm : ‖u.val‖ = 1)
    (hu : ∀ v : FormVector k, weakForm A v u = (E : ℂ) * inner ℂ v.val u.val) :
    ‖∫ t : Cell, (u.val t)^2‖^2 ≤
      ‖Class43.realFibreSpectralShellProjection A hA a ha hell hs (-k) E E u.val‖^2 := by
  have hk : u.val ∈ (fibreEigenTest A hA a ha hell E k).ker := by
    apply (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E k u.val).mpr
    apply (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mpr
    refine ⟨u,rfl,fun v => ?_⟩
    rw [inner_smul_right,hu]
  rw [singleton_realFibreSpectralShellProjection_eq_fullEnergy]
  exact integral_square_norm_sq_le_opposite_projection A hA a ha hell k E u.val hk huNorm


end PeriodicAcoustic.R158
