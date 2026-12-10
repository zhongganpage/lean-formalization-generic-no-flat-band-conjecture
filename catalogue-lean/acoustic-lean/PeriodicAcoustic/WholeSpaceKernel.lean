import PeriodicAcoustic.WholeSpaceDirectIntegral

/-! Reduction of eigenvalue existence to nonzero measurable sections of
the kernels of a norm-continuous bounded phase pencil. -/

noncomputable section

open MeasureTheory

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Bounded realization of the fibre equation at a real energy. -/
def fibreEigenTest (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k : Phase) : CellL2 →L[ℂ] CellL2 :=
  (1 + (E : ℂ)) • fibreResolvent A hA a ha hell k - ContinuousLinearMap.id ℂ CellL2

theorem continuous_fibreEigenTest (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) : Continuous (fibreEigenTest A hA a ha hell E) :=
  ((continuous_fibreResolvent A hA a ha hell).const_smul (1 + (E : ℂ))).sub continuous_const

theorem fibreEigenTest_eq_zero_iff_graph (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k : Phase) (x : CellL2) :
    fibreEigenTest A hA a ha hell E k x = 0 ↔
      (x, (E : ℂ) • x) ∈ (realFibreOperator A hA a ha hell k).graph := by
  let R := fibreResolvent A hA a ha hell k
  rw [realFibreOperator, mem_shiftedInversePMap_graph]
  change (1 + (E : ℂ)) • R x - x = 0 ↔ ∃ f, R f = x ∧ f - x = (E : ℂ) • x
  have h (f : CellL2) : f - x = (E : ℂ) • x ↔ f = (1 + (E : ℂ)) • x := by
    rw [sub_eq_iff_eq_add, add_smul, one_smul, add_comm x]
  constructor
  · intro he
    refine ⟨(1 + (E : ℂ)) • x, ?_, (h _).mpr rfl⟩
    rw [map_smul]
    exact sub_eq_zero.mp he
  · rintro ⟨f, hf, hy⟩
    rw [(h f).mp hy, map_smul] at hf
    exact sub_eq_zero.mpr hf

/-- All weak eigenvalues can be read from the bounded physical pencil. -/
theorem present_iff_fibreEigenTest (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (k : Phase) :
    Present A k E ↔ ∃ x : CellL2, x ≠ 0 ∧ fibreEigenTest A hA a ha hell E k x = 0 := by
  rw [realFibreOperator_present_iff A hA a ha hell k E]
  simp only [fibreEigenTest_eq_zero_iff_graph A hA a ha hell E k]

/-- An L² nonzero phase section of kernels gives a nonzero eigenvector in
the actual Euclidean domain. -/
theorem wholeSpaceOperator_present_of_blochKernel (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (g : BlochPhaseL2 CellL2) (hg : g ≠ 0)
    (hker : ∀ᵐ q : Cell ∂volume, fibreEigenTest A hA a ha hell E (blochPhaseLift q) (g q) = 0) :
    ∃ x : WholeSpaceL2, x ≠ 0 ∧ (x, (E : ℂ) • x) ∈ (wholeSpaceOperator A hA a ha hell).graph := by
  let B := periodicWholeSpaceBlochEquiv
  let x := B.symm g
  have hx : B x = g := B.apply_symm_apply g
  refine ⟨x, fun h => hg (hx.symm.trans (h ▸ B.map_zero)), ?_⟩
  apply (wholeSpaceOperator_graph_iff_ae_bloch A hA a ha hell _ _).mpr
  change ∀ᵐ q : Cell ∂volume, (B x q, B ((E : ℂ) • x) q) ∈ _
  rw [map_smul, hx]
  filter_upwards [hker, Lp.coeFn_smul (E : ℂ) g] with q hk hq
  rw [hq, Pi.smul_apply]
  exact (fibreEigenTest_eq_zero_iff_graph A hA a ha hell E (blochPhaseLift q) (g q)).mp hk

end PeriodicAcoustic
