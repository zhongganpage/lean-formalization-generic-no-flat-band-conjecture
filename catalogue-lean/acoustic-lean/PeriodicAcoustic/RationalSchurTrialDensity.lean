import PeriodicAcoustic.RationalSchurPhysicalRows
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Matrix

/-! Strict mass-weighted Schur inequalities persist when finite physical
trial columns are replaced by Gaussian-rational trial columns. -/

noncomputable section

open Filter Set UnitAddTorus ContinuousLinearMap
open scoped Matrix Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

namespace GaussianRat

theorem denseRange_toComplex : DenseRange toComplex := by
  let f : ℚ × ℚ → ℝ × ℝ := Prod.map (fun x => (x : ℝ)) (fun x => (x : ℝ))
  have hf : DenseRange f := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  let g := Complex.equivRealProdCLM.symm
  have h := g.surjective.denseRange.comp hf g.continuous
  apply h.mono
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨⟨a, b⟩, ?_⟩
  apply Complex.ext <;>
    simp [g, f, Complex.equivRealProdCLM_symm_apply, toComplex_eq, Complex.mul_re, Complex.mul_im]

theorem denseRange_complexMatrix (I J : Type*) :
    DenseRange (complexMatrix : Matrix I J GaussianRat → Matrix I J ℂ) :=
  DenseRange.piMap fun _ : I => DenseRange.piMap fun _ : J => denseRange_toComplex

end GaussianRat

namespace ComplexResidual

private abbrev exteriorNormedSpace (S : Finset Index) : NormedSpace ℂ (exteriorGraph 0 S) :=
  (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace

/-- The finite exterior columns depend continuously on their coefficient matrix. -/
theorem continuous_rawExteriorTrialFromMatrix (F S : Finset Index) (hFS : Disjoint F S) :
    Continuous (rawExteriorTrialFromMatrix F S hFS) := by
  let _ : NormedSpace ℂ (exteriorGraph 0 S) := exteriorNormedSpace S
  let T : Matrix F S ℂ →ₗ[ℂ] (EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) :=
    { toFun := rawExteriorTrialFromMatrix F S hFS
      map_add' M N := by
        simp only [rawExteriorTrialFromMatrix, LinearMap.add_comp, LinearMap.comp_add, map_add]
      map_smul' a M := by
        have hM : (a • M).mulVecLin = a • M.mulVecLin :=
          (Matrix.mulVecBilin ℂ ℂ).map_smul a M
        simp only [rawExteriorTrialFromMatrix, hM, LinearMap.smul_comp,
          LinearMap.comp_smul, RingHom.id_apply, map_smul] }
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ) (E := Matrix F S ℂ)
    (F' := EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) T

/-- Every physical exterior trial with fixed finite support is synthesized
by its complex coefficient matrix. -/
theorem exists_matrix_of_exterior_trial_supported (F S : Finset Index) (hFS : Disjoint F S)
    (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (hR : ∀ v, ExteriorFourierSupported F (R v)) :
    ∃ M : Matrix F S ℂ, rawExteriorTrialFromMatrix F S hFS M = R := by
  classical
  let P : (S → ℂ) →ₗ[ℂ] (F → ℂ) := (graphCoefficients 0 F).toLinearMap.comp
    ((exteriorGraph 0 S).subtype.comp
      (R.toLinearMap.comp (WithLp.linearEquiv 2 ℂ (S → ℂ)).symm.toLinearMap))
  let M := Matrix.toLin'.symm P
  have hM (v : EuclideanSpace ℂ S) : M *ᵥ v.ofLp = P v.ofLp := by
    rw [← Matrix.toLin'_apply, LinearEquiv.apply_symm_apply]
  refine ⟨M, ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
  apply formGraph_eq_of_fourierCoefficients
  intro n
  rw [rawExteriorTrialFromMatrix_coeff]
  by_cases hn : n ∈ F
  · rw [dite_eq_left hn, hM]
    exact graphCoefficients_apply 0 F (R v).1 ⟨n, hn⟩
  · rw [dite_eq_right hn]
    exact (hR v n hn).symm

private theorem continuous_comp_maps {I U V T : Type*} [TopologicalSpace I]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    {A : I → V →L[ℂ] T} {B : I → U →L[ℂ] V}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun i => (A i).comp (B i)) :=
  (compL ℂ U V T).continuous₂.comp (hA.prodMk hB)

private theorem continuous_residual_product {I X Y : Type*} [TopologicalSpace I]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : Y →L[ℂ] X) (V : X →L[ℂ] Y) {L : I → Y →L[ℂ] X} {R : I → X →L[ℂ] Y}
    (hL : Continuous L) (hR : Continuous R) :
    Continuous (fun i => ‖U - L i‖ * ‖V - R i‖) :=
  (continuous_const.sub hL).norm.mul (continuous_const.sub hR).norm

private theorem norm_product_nonneg {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (U : Y →L[ℂ] X) (V : X →L[ℂ] Y) : 0 ≤ ‖U‖ * ‖V‖ :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxRecDepth 4000 in
/-- At a fixed phase, energy and exterior weight, a passing pair with a
finite Fourier support admits Gaussian-rational trials on the same support.
The new positive margin lies strictly above the new residual product. -/
theorem exists_rationalTrial_of_massWeightedPasses (A : Field) (hA : BoundedField A)
    (E : ℝ) (z : Fin 3 → ℂ) (S F : Finset Index) (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (hR : ∀ v, ExteriorFourierSupported F (R v)) (hL : ∀ v, ExteriorFourierSupported F (L v))
    {m : ℝ} (hpass : MassWeightedPasses A hA E z S W (weightedRightTrialOfRaw W S R)
      (weightedLeftTrialOfRaw W S L) m) :
    ∃ X : RationalTrigTensor.SchurTrial S F, ∃ m' > 0,
      MassWeightedPasses A hA E z S W (weightedRightTrialOfRaw W S (X.rawRight hFS))
        (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m' := by
  obtain ⟨MR, rfl⟩ := exists_matrix_of_exterior_trial_supported F S hFS R hR
  obtain ⟨ML, rfl⟩ := exists_matrix_of_exterior_trial_supported F S hFS L hL
  let X := EuclideanSpace ℂ S
  let Y := exteriorGraph 0 S
  let C := Matrix F S ℂ × Matrix F S ℂ
  let raw := rawExteriorTrialFromMatrix F S hFS
  let J := W.exteriorChart S
  let right (c : C) := weightedRightTrialOfRaw W S (raw c.1)
  let left (c : C) := weightedLeftTrialOfRaw W S (raw c.2)
  let T := weightedExteriorCompression W A hA E z S
  let U := massWeightedUpperBlock A hA E z S W
  let V := massWeightedLowerBlock A hA E z S W
  let Γ (c : C) := massWeightedLowBlock A hA E z S - U.comp (right c) -
    (left c).comp V + (left c).comp (T.comp (right c))
  let resid (c : C) := ‖U - (left c).comp T‖ * ‖V - T.comp (right c)‖
  have hraw : Continuous raw := continuous_rawExteriorTrialFromMatrix F S hFS
  have hr {f : C → Matrix F S ℂ} (hf : Continuous f) :
      Continuous (fun c => weightedRightTrialOfRaw W S (raw (f c))) :=
    @continuous_comp_maps C X Y Y _ _ _ _ (exteriorNormedSpace S) _ (exteriorNormedSpace S)
      (fun _ => J.symm.toContinuousLinearMap) (fun c => raw (f c)) continuous_const (hraw.comp hf)
  have hright : Continuous right := hr continuous_fst
  have hleft : Continuous left :=
    (adjoint (𝕜 := ℂ) (E := X) (F := Y)).continuous.comp (hr continuous_snd)
  have hTR : Continuous (fun c => T.comp (right c)) :=
    @continuous_comp_maps C X Y Y _ _ _ _ (exteriorNormedSpace S) _ (exteriorNormedSpace S)
      (fun _ => T) right continuous_const hright
  have hLT : Continuous (fun c => (left c).comp T) :=
    @continuous_comp_maps C Y Y X _ _ (exteriorNormedSpace S) _ (exteriorNormedSpace S) _ _
      left (fun _ => T) hleft continuous_const
  have hΓ : Continuous Γ :=
    ((continuous_const.sub
      (@continuous_comp_maps C X Y X _ _ _ _ (exteriorNormedSpace S) _ _
        (fun _ => U) right continuous_const hright)).sub
      (@continuous_comp_maps C X Y X _ _ _ _ (exteriorNormedSpace S) _ _
        left (fun _ => V) hleft continuous_const)).add
      (@continuous_comp_maps C X Y X _ _ _ _ (exteriorNormedSpace S) _ _
        left (fun c => T.comp (right c)) hleft hTR)
  have hresid : Continuous resid :=
    @continuous_residual_product C X Y _ _ _ _ (exteriorNormedSpace S) U V _ _ hLT hTR
  change (∀ v, m * ‖v‖ ≤ ‖Γ (MR, ML) v‖) ∧ resid (MR, ML) < m at hpass
  let m' := (resid (MR, ML) + m) / 2
  have hresid_nonneg : 0 ≤ resid (MR, ML) :=
    @norm_product_nonneg X Y _ _ _ (exteriorNormedSpace S) _ _
  have hm' : 0 < m' := by dsimp [m']; linarith only [hpass.2, hresid_nonneg]
  have hgap : 0 < m - m' := by dsimp [m']; linarith only [hpass.2]
  have hhalf : resid (MR, ML) < m' := by dsimp [m']; linarith only [hpass.2]
  let good : Set C := {c | ‖Γ c - Γ (MR, ML)‖ < m - m' ∧ resid c < m'}
  have hopen : IsOpen good :=
    (isOpen_lt ((hΓ.sub continuous_const).norm) continuous_const).inter
      (isOpen_lt hresid continuous_const)
  have hgood : (MR, ML) ∈ good := ⟨by simpa only [sub_self, norm_zero] using hgap, hhalf⟩
  obtain ⟨q, hq⟩ := ((GaussianRat.denseRange_complexMatrix F S).prodMap
    (GaussianRat.denseRange_complexMatrix F S)).exists_mem_open hopen ⟨_, hgood⟩
  let c : C := (GaussianRat.complexMatrix q.1, GaussianRat.complexMatrix q.2)
  change ‖Γ c - Γ (MR, ML)‖ < m - m' ∧ resid c < m' at hq
  let trial : RationalTrigTensor.SchurTrial S F := ⟨q.1, q.2ᴴ⟩
  have hleft_eq : trial.rawLeftAdjoint hFS = raw c.2 := by
    simp only [RationalTrigTensor.SchurTrial.rawLeftAdjoint, trial, c, Matrix.conjTranspose_conjTranspose, raw]
  refine ⟨trial, m', hm', ?_⟩
  rw [hleft_eq]
  change (∀ v, m' * ‖v‖ ≤ ‖Γ c v‖) ∧ resid c < m'
  refine ⟨fun v => ?_, hq.2⟩
  have hnorm : ‖Γ c v - Γ (MR, ML) v‖ ≤ (m - m') * ‖v‖ := by
    rw [← sub_apply]
    exact ((Γ c - Γ (MR, ML)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hq.1.le (norm_nonneg v))
  have htriangle := norm_sub_norm_le (Γ (MR, ML) v) (Γ c v)
  rw [norm_sub_rev] at htriangle
  linarith only [hpass.1 v, hnorm, htriangle]

end ComplexResidual

end PeriodicAcoustic
