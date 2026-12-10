import PeriodicAcoustic.PassiveSliceCoordinates
import PeriodicAcoustic.ResidualTruncationPhysicalWeights

/-! Transfer a local passive Poincaré floor, varying measurably in the
active point, to the full Bloch form on the zero-passive-mean complement. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Pull a scalar on the active coordinates back to the full unit cell. -/
def passiveSliceLift (P : Finset (Fin 3)) (ν : ActiveCell P → ℝ) : Cell → ℝ :=
  fun x => ν ((passiveSliceChart P x).2)

@[simp] theorem passiveSliceLift_on_slice (P : Finset (Fin 3)) (ν : ActiveCell P → ℝ)
    (y : PassiveCell P) (t : ActiveCell P) : passiveSliceLift P ν ((passiveSliceChart P).symm (y,t)) = ν t := by
  unfold passiveSliceLift
  rw [MeasurableEquiv.apply_symm_apply]

/-- The pointwise shifted gradient of a finite Fourier polynomial. -/
def classicalFourierGradient (k : Phase) (S : Finset Index) (c : Index → ℂ) (x : Cell)
    (i : Fin 3) : ℂ := classicalFourierPolynomial S (fun n => (momentum k n i : ℂ)*c n) x

/-- The local lower bound on arbitrary finite sections with zero passive
mean. For a passive tensor extended by zero active rows and columns, the
form in this definition involves only passive derivatives. -/
def PassiveSlicePoincare (P : Finset (Fin 3)) (C : Field) (ν : ActiveCell P → ℝ) (k : Phase) : Prop :=
  ∀ᵐ t ∂(volume : Measure (ActiveCell P)), ∀ (S : Finset Index) (c : Index → ℂ),
    (∫ y : PassiveCell P, classicalFourierPolynomial S c ((passiveSliceChart P).symm (y,t))) = 0 →
    ν t * (∫ y : PassiveCell P, ‖classicalFourierPolynomial S c ((passiveSliceChart P).symm (y,t))‖^2) ≤
      ∫ y : PassiveCell P, (pairing C ((passiveSliceChart P).symm (y,t))
        (classicalFourierGradient k S c ((passiveSliceChart P).symm (y,t)))
        (classicalFourierGradient k S c ((passiveSliceChart P).symm (y,t)))).re

/-- A local integrated inequality may be transferred through the product
chart by Bochner Fubini and monotonicity. -/
theorem integral_le_of_passive_slice_le (P : Finset (Fin 3)) {F G : Cell → ℝ}
    (hF : Integrable F) (hG : Integrable G)
    (h : ∀ᵐ t ∂(volume : Measure (ActiveCell P)),
      (∫ y : PassiveCell P, F ((passiveSliceChart P).symm (y,t))) ≤
        ∫ y : PassiveCell P, G ((passiveSliceChart P).symm (y,t))) :
    (∫ x, F x) ≤ ∫ x, G x := by
  let e := passiveSliceChart P
  have hm := (passiveSliceChart_preserves_measure P).symm
  have hiF := (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hiG := (hm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
  rw [integral_passive_slices P hF,integral_passive_slices P hG]
  exact integral_mono_ae hiF.integral_prod_right hiG.integral_prod_right h

theorem potentialOperator_re_eq_weighted_integral (V : Cell → ℝ) (hV : BoundedPotential V) (f : CellL2) :
    Integrable (fun x => V x*‖f x‖^2) ∧
      (inner ℂ f (potentialOperator V hV f)).re = ∫ x, V x*‖f x‖^2 := by
  have hi : Integrable (fun x => inner ℂ (f x) ((V x : ℂ)*f x)) := by
    apply (L2.integrable_inner (𝕜 := ℂ) f (potentialOperator V hV f)).congr
    filter_upwards [potentialOperator_ae V hV f] with x hx
    rw [hx]
  have hpoint (x : Cell) : (inner ℂ (f x) ((V x : ℂ)*f x)).re = V x*‖f x‖^2 := by
    rw [← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    norm_cast
  constructor
  · exact hi.re.congr (Eventually.of_forall hpoint)
  · rw [inner_potentialOperator]
    change RCLike.re (∫ x, inner ℂ (f x) ((V x : ℂ)*f x)) = _
    rw [← integral_re hi]
    exact integral_congr_ae (Eventually.of_forall hpoint)

theorem weakForm_re_eq_integral_pairing (C : Field) (hC : BoundedField C) {k : Phase} (u : FormVector k) :
    Integrable (fun x => (pairing C x (fun j => u.grad j x) (fun j => u.grad j x)).re) ∧
      (weakForm C u u).re = ∫ x, (pairing C x (fun j => u.grad j x) (fun j => u.grad j x)).re := by
  obtain ⟨b,hb⟩ := hC.bound
  have ht (i j : Fin 3) : Integrable (fun x => (C x i j : ℂ)*inner ℂ (u.grad i x) (u.grad j x)) :=
    (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hC.measurable i j)) (by simpa using hb i j)
  have hi : Integrable (fun x => pairing C x (fun j => u.grad j x) (fun j => u.grad j x)) := by
    unfold pairing
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ht i j
  refine ⟨hi.re,?_⟩
  change RCLike.re (∫ x, pairing C x (fun j => u.grad j x) (fun j => u.grad j x)) = _
  exact (integral_re hi).symm

private theorem passiveSlicePoincare_truncation {P : Finset (Fin 3)} {C : Field} (hC : BoundedField C)
    {ν : ActiveCell P → ℝ} (hν : BoundedPotential (passiveSliceLift P ν))
    {k : Phase} (hlocal : PassiveSlicePoincare P C ν k) (u : FormVector k)
    (hu : passiveMeanL2 P u.val = 0) (S : Finset Index) :
    (inner ℂ (truncateFormVector k S u).val
      (potentialOperator (passiveSliceLift P ν) hν (truncateFormVector k S u).val)).re ≤
      (weakForm C (truncateFormVector k S u) (truncateFormVector k S u)).re := by
  let v := truncateFormVector k S u
  let c := mFourierCoeff u.val
  let F (x : Cell) := passiveSliceLift P ν x * ‖classicalFourierPolynomial S c x‖^2
  let G (x : Cell) := (pairing C x (classicalFourierGradient k S c x) (classicalFourierGradient k S c x)).re
  obtain ⟨hFi,hFe⟩ := potentialOperator_re_eq_weighted_integral (passiveSliceLift P ν) hν v.val
  obtain ⟨hGi,hGe⟩ := weakForm_re_eq_integral_pairing C hC v
  have hFae : (fun x : Cell => passiveSliceLift P ν x * ‖v.val x‖^2) =ᵐ[volume] F := by
    filter_upwards [fourierPolynomial_ae_classical S c] with x hx
    change v.val x = classicalFourierPolynomial S c x at hx
    simp only [F,hx]
  have hga (i : Fin 3) : ∀ᵐ x ∂(volume : Measure Cell), v.grad i x = classicalFourierGradient k S c x i := by
    have hcoeff : mFourierCoeff (u.grad i) = fun n => (momentum k n i : ℂ)*c n := funext (u.grad_coeff i)
    simp only [v,truncateFormVector,classicalFourierGradient,hcoeff]
    exact fourierPolynomial_ae_classical S (fun n => (momentum k n i : ℂ)*c n)
  have hGae : (fun x : Cell => (pairing C x (fun j => v.grad j x) (fun j => v.grad j x)).re) =ᵐ[volume] G := by
    filter_upwards [ae_all_iff.mpr hga] with x hx
    simp only [G,hx]
  change (inner ℂ v.val (potentialOperator (passiveSliceLift P ν) hν v.val)).re ≤ (weakForm C v v).re
  rw [hFe,hGe,integral_congr_ae hFae,integral_congr_ae hGae]
  apply integral_le_of_passive_slice_le P (hFi.congr hFae) (hGi.congr hGae)
  filter_upwards [hlocal] with t ht
  have hmean := classicalFourierPolynomial_passive_mean_zero P S c
    (fun n _ hn => (passiveMeanL2_eq_zero_iff P u.val).mp hu n hn) t
  simpa only [F,G,passiveSliceLift_on_slice,integral_const_mul] using ht S c hmean

/-- The slice Poincaré estimate holds on the actual full weak form domain.
Fourier truncation serves only to prove the comparison of the two forms. -/
theorem weakForm_lower_of_passiveSlicePoincare {P : Finset (Fin 3)} {C : Field} (hC : BoundedField C)
    {ν : ActiveCell P → ℝ} (hν : BoundedPotential (passiveSliceLift P ν))
    {k : Phase} (hlocal : PassiveSlicePoincare P C ν k) (u : FormVector k)
    (hu : passiveMeanL2 P u.val = 0) :
    (inner ℂ u.val (potentialOperator (passiveSliceLift P ν) hν u.val)).re ≤ (weakForm C u u).re := by
  let N := potentialOperator (passiveSliceLift P ν) hν
  have hv := tendsto_truncate_val k u
  have hN := N.continuous.continuousAt.tendsto.comp hv
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (hv.inner (𝕜 := ℂ) hN)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_weakForm_truncateBoth C hC k u u)
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (passiveSlicePoincare_truncation hC hν hlocal u hu))

end PeriodicAcoustic
