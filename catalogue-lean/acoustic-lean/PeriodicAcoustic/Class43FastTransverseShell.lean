import PeriodicAcoustic.Class41LayeredShiftClearance

/-! Actual padded shell bounds for arbitrary stationary transverse metrics.
The two carrier coordinates enter symmetrically, with one nonzero
coordinate chosen for each retained carrier. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace

namespace PeriodicAcoustic.Class43

open Class35 Class38 Class41
attribute [local instance] circleHaarMeasureSpace

/-- The two-dimensional carrier lifted to a character of the whole cell,
with zero axial component. -/
def transverseCarrier (q : TransverseIndex) : Index := Fin.cases 0 q

private theorem exists_transverseCarrier_coordinate (q : TransverseIndex) (hq : q ≠ 0) :
    ∃ j : Fin 2, q j ≠ 0 := by
  by_contra! h
  exact hq (funext h)

/-- The fast-envelope norm bound on the physical padded shell holds for
arbitrary continuous positive transverse blocks at every real phase. -/
theorem paddedTransverseRowShell_fastEnvelope_compression_le
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (p : ℝ) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField (fun _ => p) G 0) a)
    (b : TransversePhase) {E L : ℝ} (hEL : 0 ≤ E+L)
    (q : TransverseIndex) (j : Fin 2) (hq : q j ≠ 0) (N : ℕ) (hN : 0 < N)
    (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) (r m : ℤ) :
    let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
    let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
    let Mj := ‖(⟨scalarMomentum j.succ f,(smooth_scalarMomentum hf j.succ).continuous⟩ : C(Cell, ℂ))‖
    ‖(P r).comp ((fastEnvelopeMultiplier (transverseCarrier q) N f hf).comp (P m))‖ ≤
      ((2*M+Mj)*Real.sqrt ((E+L)/a+1)) / (2*Real.pi*(N : ℝ)*|(q j : ℝ)|) := by
  dsimp only
  rw [paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell b E L r,
    paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym p ha hell b E L m]
  let A := stationaryField (fun _ => p) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => p) G 0 continuous_const hG)
  let hAs := stationaryField_symmetric (fun _ => p) G 0 hGsym
  let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
  let W := paddedTransverseRowShell G hG hGsym p ha hell b 0 E L 0
  have hW : FibreRayleighCeiling A k (E+L) W :=
    realFibreSpectralShell_rayleighCeiling A hA a ha hell hAs k (E-L) (E+L)
  have hq' : transverseCarrier q j.succ ≠ 0 := hq
  exact smooth_fast_shell_compression_le hA ha hell hEL k W W hW hW
    (transverseCarrier q) j.succ N hN hq' f hf

private theorem sandwich_sum_apply {ι : Type*} (S : Finset ι)
    (P Q : CellL2 →L[ℂ] CellL2) (U : ι → CellL2 →L[ℂ] CellL2) :
    P.comp ((∑ i ∈ S, U i).comp Q) = ∑ i ∈ S, P.comp ((U i).comp Q) := by
  ext x : 1
  simp only [ContinuousLinearMap.comp_apply,sum_apply,map_sum]

private def fastShellModeBudget {ι : Type*} (q : ι → TransverseIndex) (j : ι → Fin 2)
    (f : ι → Cell → ℂ) (hf : ∀ i, SmoothPeriodicScalar (f i)) (i : ι) : ℝ :=
  (2 * ‖(⟨f i,(hf i).continuous⟩ : C(Cell, ℂ))‖ +
    ‖(⟨scalarMomentum (j i).succ (f i),(smooth_scalarMomentum (hf i) (j i).succ).continuous⟩ :
      C(Cell, ℂ))‖) / (2*Real.pi*|(q i (j i) : ℝ)|)

private theorem fastShellModeBudget_nonnegative {ι : Type*} (q : ι → TransverseIndex)
    (j : ι → Fin 2) (f : ι → Cell → ℂ) (hf : ∀ i, SmoothPeriodicScalar (f i)) (i : ι) :
    0 ≤ fastShellModeBudget q j f hf i := by
  unfold fastShellModeBudget
  positivity

/-- Uniformly for all real phases and all admissible choices of padding,
a fixed finite sum of smooth envelopes times nonzero fast transverse
characters has arbitrarily small compression on a quadratic energy
window. -/
theorem exists_quadraticWindow_fastTransverse_shell_compression_le {ι : Type*}
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    {a L δ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (S : Finset ι) (q : ι → TransverseIndex) (hq : ∀ i ∈ S, q i ≠ 0)
    (f : ι → Cell → ℂ) (hf : ∀ i, SmoothPeriodicScalar (f i)) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ E ∈ Icc 0 (η*(N:ℝ)^2), ∀ (p : ℝ)
      (hell : RealElliptic (stationaryField (fun _ => p) G 0) a)
      (b : TransversePhase) (r m : ℤ),
      let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
      let U := ∑ i ∈ S, fastEnvelopeMultiplier (transverseCarrier (q i)) N (f i) (hf i)
      ‖(P r).comp (U.comp (P m))‖ ≤ δ := by
  let j (i : ι) := if h : ∃ j : Fin 2, q i j ≠ 0 then Classical.choose h else 0
  have hj (i : ι) (hi : i ∈ S) : q i (j i) ≠ 0 := by
    have h := exists_transverseCarrier_coordinate (q i) (hq i hi)
    simpa only [j,dite_eq_left h] using Classical.choose_spec h
  let C := ∑ i ∈ S, fastShellModeBudget q j f hf i / Real.sqrt a
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    div_nonneg (fastShellModeBudget_nonnegative q j f hf i) (Real.sqrt_nonneg a)
  obtain ⟨η,hη,N₀,hN₀,hSmall⟩ := sqrt_energy_div_le_on_quadratic_window
    (add_nonneg hL ha.le) hC hδ
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop N₀] with N hN
  intro E hE p hell b r m
  dsimp only
  let P (i : ℤ) := (paddedTransverseRowShell G hG hGsym p ha hell b 0 E L i).starProjection
  let U (i : ι) := fastEnvelopeMultiplier (transverseCarrier (q i)) N (f i) (hf i)
  let R (i : ι) := (P r).comp ((U i).comp (P m))
  have hEL : 0 ≤ E+L := add_nonneg hE.1 hL
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN₀.trans_le hN
  have hRoot : Real.sqrt ((E+L)/a+1) = Real.sqrt (E+(L+a))/Real.sqrt a := by
    rw [show (E+L)/a+1 = (E+(L+a))/a from by field_simp [ha.ne']; ring,
      Real.sqrt_div (add_nonneg hE.1 (add_nonneg hL ha.le))]
  change ‖(P r).comp ((∑ i ∈ S, U i).comp (P m))‖ ≤ _
  rw [sandwich_sum_apply]
  calc
    ‖∑ i ∈ S, R i‖ ≤ ∑ i ∈ S, ‖R i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ S, fastShellModeBudget q j f hf i / Real.sqrt a *
        (Real.sqrt (E+(L+a))/(N:ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hb := paddedTransverseRowShell_fastEnvelope_compression_le G hG hGsym p ha hell
        b hEL (q i) (j i) (hj i hi) N (hN₀.trans_le hN) (f i) (hf i) r m
      dsimp only at hb
      rw [hRoot] at hb
      refine hb.trans_eq ?_
      have hqR : (q i (j i) : ℝ) ≠ 0 := by exact_mod_cast hj i hi
      unfold fastShellModeBudget
      field_simp [hNR.ne',Real.pi_ne_zero,(Real.sqrt_pos.mpr ha).ne',(abs_pos.mpr hqR).ne']
    _ = C*Real.sqrt (E+(L+a))/(N:ℝ) := by rw [← Finset.sum_mul, ← mul_div_assoc]
    _ ≤ δ := hSmall N hN E hE

end PeriodicAcoustic.Class43