import PeriodicAcoustic.PhysicalFibreGap
import PeriodicAcoustic.SelfAdjointFibre
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Real spectral sets for the actual unbounded physical fibre and the gap
predicate in normalized energy. The spectral set is defined using the
bounded two-sided inverse of the shifted operator on its graph. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The real resolvent of a partially defined operator, expressed by the
bounded inverse of `T - E` with values in the operator domain. -/
def realOperatorResolventSet {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {E | ∃ R : H →L[ℂ] H,
    (∀ f, (R f, f+(E : ℂ) • R f) ∈ T.graph) ∧
    ∀ x y, (x,y) ∈ T.graph → R (y-(E : ℂ) • x) = x}

/-- The real energies outside the resolvent set. -/
def realOperatorSpectrum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) : Set ℝ := (realOperatorResolventSet T)ᶜ

/-- Real eigenvalues of the actual partially defined operator. -/
def realOperatorPointSpectrum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {E | ∃ x : H, x ≠ 0 ∧ (x,(E : ℂ) • x) ∈ T.graph}

/-- The real spectrum in units of `c` physical energy units. -/
def normalizedRealOperatorSpectrum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (c : ℝ) : Set ℝ := (fun e => c*e) ⁻¹' realOperatorSpectrum T

/-- Compactness of the physical reference resolvent makes the set of weak
fibre energies closed in the physical energy variable. -/
theorem isClosed_realFibrePresent (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) : IsClosed {E : ℝ | Present A k E} := by
  let R := fibreResolvent A hA a ha hell k
  let n (E : ℝ) := (max E 0+1)⁻¹
  have hn : Continuous n := ((continuous_id.max continuous_const).add continuous_const).inv₀
    (fun E => (add_pos_of_nonneg_of_pos (le_max_right E 0) zero_lt_one).ne')
  have hclosed : IsClosed (Ici (0 : ℝ) ∩ n ⁻¹' spectrum ℝ R) :=
    isClosed_Ici.inter ((spectrum.isClosed R).preimage hn)
  convert hclosed using 1
  ext E
  change Present A k E ↔ 0 ≤ E ∧ n E ∈ spectrum ℝ R
  have hmap (hE : 0 ≤ E) : n E ∈ spectrum ℝ R ↔ Present A k E := by
    have hnE : n E ≠ 0 := inv_ne_zero (add_pos_of_nonneg_of_pos (le_max_right E 0) zero_lt_one).ne'
    have hphys : (n E)⁻¹-1 = E := by simp [n,max_eq_left hE]
    simpa only [R,hphys] using mem_fibreResolvent_spectrum_iff_present A hA a ha hell k hnE
  constructor
  · intro hE
    have hp := present_nonneg ha.le hA hell hE
    exact ⟨hp,(hmap hp).mpr hE⟩
  · rintro ⟨hE,hsp⟩
    exact (hmap hE).mp hsp

/-- At a real energy outside the weak eigenset, the actual unbounded fibre
has a bounded two-sided inverse for its shift. -/
theorem realFibreOperator_mem_realResolventSet_iff_not_present (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (E : ℝ) :
    E ∈ realOperatorResolventSet (realFibreOperator A hA a ha hell k) ↔ ¬ Present A k E := by
  let T := realFibreOperator A hA a ha hell k
  have hgraph x y := realFibreOperator_mem_graph_iff_weak A hA a ha hell k x y
  constructor
  · rintro ⟨R,_,hle⟩ hp
    obtain ⟨x,hx,hxe⟩ := (realFibreOperator_present_iff A hA a ha hell k E).mp hp
    apply hx
    simpa using (hle x ((E : ℂ) • x) hxe).symm
  · intro hnot
    let S : Set ℝ := {F | Present A k F}
    have hopen : IsOpen Sᶜ := (isClosed_realFibrePresent A hA a ha hell k).isOpen_compl
    obtain ⟨γ,hγ,hball⟩ := Metric.isOpen_iff.mp hopen E hnot
    have hgap (F : ℝ) (hF : Present A k ((1 : ℝ)*F)) : γ ≤ |F-E| := by
      by_contra! hd
      have hdist : dist F E < γ := by simpa only [Real.dist_eq] using hd
      have hf : F ∈ S := by
        change Present A k F
        simpa only [one_mul] using hF
      exact (hball hdist) hf
    obtain ⟨R,_,hsolve⟩ := exists_fibreGapSolution A hA hsym a ha hell k
      (c := 1) (s := E) (by norm_num) hγ hgap
    have hright (f : CellL2) : (R f,f+(E : ℂ) • R f) ∈ T.graph := by
      obtain ⟨u,hu,hw⟩ := hsolve f
      apply (hgraph _ _).mpr
      refine ⟨u,hu,fun v => ?_⟩
      rw [hw,hu,inner_add_right,inner_smul_right]
      simp only [Complex.ofReal_one,one_mul,add_comm]
    refine ⟨R,hright,?_⟩
    intro x y hxy
    let f := y-(E : ℂ) • x
    let z := R f
    have hz : (z,f+(E : ℂ) • z) ∈ T.graph := hright f
    have he : (x-z,(E : ℂ) • (x-z)) ∈ T.graph := by
      have hd := T.graph.sub_mem hxy hz
      change (x-z, y-(f+(E : ℂ) • z)) ∈ T.graph at hd
      have hh : y-(f+(E : ℂ) • z) = (E : ℂ) • (x-z) := by
        dsimp only [f]
        rw [smul_sub]
        abel
      rwa [hh] at hd
    by_contra hnz
    apply hnot
    exact (realFibreOperator_present_iff A hA a ha hell k E).mpr
      ⟨x-z,sub_ne_zero.mpr (Ne.symm hnz),he⟩

/-- The actual real spectrum of the unbounded physical fibre is its weak
eigenset. In particular there is no additional real continuous spectrum
at a fixed phase. -/
theorem realFibreOperator_realSpectrum_eq_present (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) :
    realOperatorSpectrum (realFibreOperator A hA a ha hell k) = {E | Present A k E} := by
  ext E
  change (E ∉ realOperatorResolventSet (realFibreOperator A hA a ha hell k)) ↔ Present A k E
  rw [realFibreOperator_mem_realResolventSet_iff_not_present A hA hsym a ha hell k E,not_not]

theorem realFibreOperator_realSpectrum_eq_pointSpectrum (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) :
    realOperatorSpectrum (realFibreOperator A hA a ha hell k) =
      realOperatorPointSpectrum (realFibreOperator A hA a ha hell k) := by
  rw [realFibreOperator_realSpectrum_eq_present A hA hsym a ha hell k]
  ext E
  exact realFibreOperator_present_iff A hA a ha hell k E

/-- The spectrum here belongs to the closed, densely defined physical
operator supplied by the form representation. -/
theorem realFibreOperator_isClosed (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : (realFibreOperator A hA a ha hell k).IsClosed :=
  (realFibreOperator_isSelfAdjoint A hA hsym a ha hell k).isClosed

theorem realFibreOperator_realSpectrum_nonempty (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) :
    (realOperatorSpectrum (realFibreOperator A hA a ha hell k)).Nonempty := by
  let R := fibreResolvent A hA a ha hell k
  let x : CellL2 := mFourierBasis (d := Fin 3) 0
  have hx : x ≠ 0 := (mFourierBasis (d := Fin 3)).orthonormal.ne_zero 0
  let : Nontrivial CellL2 := ⟨⟨x,0,hx⟩⟩
  have hRne : R ≠ 0 := by
    intro h
    apply hx
    apply fibreResolvent_injective A hA a ha hell k
    change R x = R 0
    rw [h]
    rfl
  have hR : 0 ≤ R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_def'.mpr ⟨fibreResolvent_isSelfAdjoint A hA hsym a ha hell k,
      fun v => by
        change 0 ≤ (inner ℂ (R v) v).re
        rw [← inner_conj_symm _ v,Complex.conj_re]
        exact fibreResolvent_re_inner_nonneg A hA a ha hell k v⟩)
  refine ⟨‖R‖⁻¹-1,?_⟩
  rw [realFibreOperator_realSpectrum_eq_present A hA hsym a ha hell k]
  exact (mem_fibreResolvent_spectrum_iff_present A hA a ha hell k (norm_ne_zero_iff.mpr hRne)).mp
    (CStarAlgebra.norm_mem_spectrum_of_nonneg R hR)

/-- At a real non-eigenvalue the exact distance to the normalized physical
spectrum is strictly positive. Both closedness and nonemptiness are used. -/
theorem normalizedRealFibreSpectrum_infDist_pos_iff_not_present (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    0 < Metric.infDist s (normalizedRealOperatorSpectrum (realFibreOperator A hA a ha hell k) c) ↔
      ¬ Present A k (c*s) := by
  let P := realOperatorSpectrum (realFibreOperator A hA a ha hell k)
  let N := normalizedRealOperatorSpectrum (realFibreOperator A hA a ha hell k) c
  have he : P = {E | Present A k E} := realFibreOperator_realSpectrum_eq_present A hA hsym a ha hell k
  have hclose : IsClosed P := he ▸ isClosed_realFibrePresent A hA a ha hell k
  have hnclose : IsClosed N := hclose.preimage (continuous_const.mul continuous_id)
  obtain ⟨E,hE⟩ := realFibreOperator_realSpectrum_nonempty A hA hsym a ha hell k
  have hnon : N.Nonempty := by
    refine ⟨E/c,?_⟩
    change c*(E/c) ∈ P
    rwa [mul_div_cancel₀ _ hc.ne']
  change 0 < Metric.infDist s N ↔ _
  rw [← hnclose.notMem_iff_infDist_pos hnon]
  change (c*s ∉ P) ↔ _
  rw [he]
  rfl

/-- A lower bound on distance to the normalized real operator spectrum
supplies exactly the gap hypothesis used in the physical weak solve. -/
theorem exists_fibreGapSolution_of_normalizedSpectrum_infDist (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) {c s γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hgap : γ ≤ Metric.infDist s (normalizedRealOperatorSpectrum (realFibreOperator A hA a ha hell k) c)) :
    ∃ R : CellL2 →L[ℂ] CellL2, ‖R‖ ≤ γ⁻¹ ∧
      ∀ f : CellL2, ∃ u : FormVector k, u.val = R f ∧
        ∀ v : FormVector k, weakForm A v u =
          (c : ℂ) * ((s : ℂ) * inner ℂ v.val u.val + inner ℂ v.val f) := by
  apply exists_fibreGapSolution A hA hsym a ha hell k hc hγ
  intro E hE
  have he : E ∈ normalizedRealOperatorSpectrum (realFibreOperator A hA a ha hell k) c := by
    change c*E ∈ realOperatorSpectrum (realFibreOperator A hA a ha hell k)
    rw [realFibreOperator_realSpectrum_eq_present A hA hsym a ha hell k]
    exact hE
  exact hgap.trans ((Metric.infDist_le_dist_of_mem he).trans_eq (by rw [Real.dist_eq,abs_sub_comm]))

/-- With distance measured in physical energy units, the dimensionless
gap hypothesis scales by exactly the positive energy unit `c`. -/
theorem exists_fibreGapSolution_of_physicalSpectrum_infDist (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) {c s γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hgap : c*γ ≤ Metric.infDist (c*s) (realOperatorSpectrum (realFibreOperator A hA a ha hell k))) :
    ∃ R : CellL2 →L[ℂ] CellL2, ‖R‖ ≤ γ⁻¹ ∧
      ∀ f : CellL2, ∃ u : FormVector k, u.val = R f ∧
        ∀ v : FormVector k, weakForm A v u =
          (c : ℂ) * ((s : ℂ) * inner ℂ v.val u.val + inner ℂ v.val f) := by
  apply exists_fibreGapSolution A hA hsym a ha hell k hc hγ
  intro E hE
  have he : c*E ∈ realOperatorSpectrum (realFibreOperator A hA a ha hell k) := by
    rw [realFibreOperator_realSpectrum_eq_present A hA hsym a ha hell k]
    exact hE
  have h := hgap.trans (Metric.infDist_le_dist_of_mem he)
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hc,abs_sub_comm s E] at h
  exact (mul_le_mul_iff_right₀ hc).mp h

end PeriodicAcoustic
