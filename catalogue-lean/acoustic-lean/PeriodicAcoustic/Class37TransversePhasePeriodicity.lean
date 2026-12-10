import PeriodicAcoustic.Class37TransversePotential
import PeriodicAcoustic.Class37CentralPhaseSelection

/-! Reciprocal lattice periodicity of the actual transverse weak
Schrödinger fibre, and selection of one phase for finitely many translates. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem transverseChar_mul_mem (r : TransverseIndex) (f : TransverseL2) :
    MemLp (fun x => mFourier r x * f x) 2 (volume : Measure TransverseCell) := by
  apply (Lp.memLp f).mul' (p := ⊤)
  exact memLp_top_of_bound (mFourier r).continuous.aestronglyMeasurable 1
    (.of_forall fun x => ((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)

private def transverseCharMul (r : TransverseIndex) (f : TransverseL2) : TransverseL2 :=
  (transverseChar_mul_mem r f).toLp _

private theorem transverseCharMul_ae (r : TransverseIndex) (f : TransverseL2) :
    ∀ᵐ x ∂(volume : Measure TransverseCell), transverseCharMul r f x = mFourier r x * f x :=
  (transverseChar_mul_mem r f).coeFn_toLp

private theorem transverseCharMul_coeff (r : TransverseIndex) (f : TransverseL2)
    (n : TransverseIndex) :
    mFourierCoeff (transverseCharMul r f) n = mFourierCoeff f (n-r) := by
  apply integral_congr_ae
  filter_upwards [transverseCharMul_ae r f] with x hx
  change mFourier (-n) x * transverseCharMul r f x = mFourier (-(n-r)) x * f x
  rw [hx, ← mul_assoc, ← mFourier_add, show -n+r = -(n-r) by abel]

private theorem transverseCharMul_ne {f : TransverseL2} (hf : f ≠ 0) (r : TransverseIndex) :
    transverseCharMul r f ≠ 0 := by
  intro h
  apply hf
  apply (mFourierBasis (d := Fin 2)).repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  have he := transverseCharMul_coeff r f (n+r)
  rw [add_sub_cancel_right, h, ← mFourierBasis_repr, map_zero] at he
  simpa only [mFourierBasis_repr,lp.coeFn_zero,Pi.zero_apply] using he.symm

private def shiftTransverseVector {b l : TransversePhase} (r : TransverseIndex)
    (h : ∀ i, l i = b i-2*Real.pi*(r i : ℝ)) (u : TransverseFormVector b) : TransverseFormVector l where
  val := transverseCharMul r u.val
  grad j := transverseCharMul r (u.grad j)
  grad_coeff j n := by
    rw [transverseCharMul_coeff, transverseCharMul_coeff, u.grad_coeff]
    congr 2
    simp only [transverseMomentum, h, Pi.sub_apply, Int.cast_sub]
    ring

private theorem transverseChar_inner (r : TransverseIndex) (x : TransverseCell) (a b : ℂ) :
    inner ℂ a (mFourier r x*b) = inner ℂ (mFourier (-r) x*a) b := by
  simp only [RCLike.inner_apply, mFourier_neg, map_mul, Complex.conj_conj]
  ring

private theorem shift_transverseSchrodingerPresent (M : Matrix (Fin 2) (Fin 2) ℝ)
    (V : TransverseCell → ℝ) (hV : Continuous V) {b l : TransversePhase} (r : TransverseIndex)
    (h : ∀ i, l i = b i-2*Real.pi*(r i : ℝ)) (E : ℝ) :
    TransverseSchrodingerPresent M V hV b E → TransverseSchrodingerPresent M V hV l E := by
  have hback (i : Fin 2) : b i = l i-2*Real.pi*((-r) i : ℝ) := by
    rw [h, Pi.neg_apply, Int.cast_neg]
    ring
  rintro ⟨u,hu,he⟩
  let u' := shiftTransverseVector r h u
  refine ⟨u',transverseCharMul_ne hu r,fun v => ?_⟩
  let v' := shiftTransverseVector (-r) hback v
  have hform : transverseWeakForm (fun _ => M) v u' = transverseWeakForm (fun _ => M) v' u := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun j => transverseCharMul_ae r (u.grad j)),
      ae_all_iff.mpr (fun j => transverseCharMul_ae (-r) (v.grad j))] with x hx hy
    change (∑ i, ∑ j, (M i j : ℂ)*inner ℂ (v.grad i x) (transverseCharMul r (u.grad j) x)) =
      ∑ i, ∑ j, (M i j : ℂ)*inner ℂ (transverseCharMul (-r) (v.grad i) x) (u.grad j x)
    simp only [hx,hy,transverseChar_inner]
  have hpot : inner ℂ v.val (transversePotential V hV u'.val) =
      inner ℂ v'.val (transversePotential V hV u.val) := by
    rw [inner_transversePotential, inner_transversePotential]
    apply integral_congr_ae
    filter_upwards [transverseCharMul_ae r u.val, transverseCharMul_ae (-r) v.val] with x hx hy
    change inner ℂ (v.val x) ((V x : ℂ)*transverseCharMul r u.val x) =
      inner ℂ (transverseCharMul (-r) v.val x) ((V x : ℂ)*u.val x)
    rw [hx,hy,mul_left_comm (V x : ℂ),transverseChar_inner]
  have hmass : inner ℂ v.val u'.val = inner ℂ v'.val u.val := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [transverseCharMul_ae r u.val, transverseCharMul_ae (-r) v.val] with x hx hy
    change inner ℂ (v.val x) (transverseCharMul r u.val x) =
      inner ℂ (transverseCharMul (-r) v.val x) (u.val x)
    rw [hx, hy, transverseChar_inner]
  rw [hform,hpot,hmass]
  exact he v'

/-- Adding any reciprocal lattice vector to the real two-dimensional
phase preserves presence for the same physical energy. -/
theorem transverseSchrodingerPresent_add_latticeShift_iff (M : Matrix (Fin 2) (Fin 2) ℝ)
    (V : TransverseCell → ℝ) (hV : Continuous V) (b : TransversePhase) (r : TransverseIndex) (E : ℝ) :
    TransverseSchrodingerPresent M V hV (b+transverseLatticeShift (2*Real.pi) r) E ↔
      TransverseSchrodingerPresent M V hV b E := by
  constructor
  · apply shift_transverseSchrodingerPresent M V hV r _ E
    intro i
    simp only [transverseLatticeShift, Pi.add_apply, add_sub_cancel_right]
  · apply shift_transverseSchrodingerPresent M V hV (-r) _ E
    intro i
    simp only [transverseLatticeShift, Pi.add_apply, Pi.neg_apply, Int.cast_neg, mul_neg, sub_neg_eq_add]

/-- A uniform thin-band estimate for the genuine transverse Schrödinger
fibres gives a phase omitting every energy in every translated band. -/
theorem exists_uniform_transverseSchrodinger_phase_avoidance {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (V : TransverseCell → ℝ) (hV : Continuous V)
    (hMeas : ∀ e g, MeasurableSet {b ∈ transversePhaseBox (2*Real.pi) |
      ∃ E ∈ Icc (e-g) (e+g), TransverseSchrodingerPresent M V hV b E})
    (hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ g : ℝ, 0 < g ∧ ∀ e,
      volume {b ∈ transversePhaseBox (2*Real.pi) |
        ∃ E ∈ Icc (e-g) (e+g), TransverseSchrodingerPresent M V hV b E} < ε) :
    ∃ g > 0, ∀ (offset : ι → TransversePhase) (center : ι → ℝ),
      ∃ b ∈ transversePhaseBox (2*Real.pi), ∀ i, ∀ E ∈ Icc (center i-g) (center i+g),
        ¬ TransverseSchrodingerPresent M V hV (b+offset i) E := by
  let Bad (e g : ℝ) : Set TransversePhase := {b | ∃ E ∈ Icc (e-g) (e+g),
    TransverseSchrodingerPresent M V hV b E}
  have hper (e g : ℝ) (b : TransversePhase) (r : TransverseIndex) (hb : b ∈ Bad e g) :
      b+transverseLatticeShift (2*Real.pi) r ∈ Bad e g := by
    obtain ⟨E,hE,h⟩ := hb
    exact ⟨E,hE,(transverseSchrodingerPresent_add_latticeShift_iff M V hV b r E).mpr h⟩
  obtain ⟨g,hg,h⟩ := exists_uniform_translated_phase_avoidance (ι := ι)
    (p := 2*Real.pi) (by positivity) Bad hMeas hper hsmall
  refine ⟨g,hg,fun offset center => ?_⟩
  obtain ⟨b,hb,havoid⟩ := h offset center
  exact ⟨b,hb,fun i E hE hP => havoid i ⟨E,hE,hP⟩⟩

end PeriodicAcoustic.Class37
