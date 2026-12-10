import PeriodicAcoustic.Class201GeneralIncrementDrift
import PeriodicAcoustic.Class201PanelNonpersistence
import PeriodicAcoustic.ResolventIncrementGenericity

/-! Nonpersistence of all common spectral labels in the closure of
physical measurable-base families, for a finite separating increment panel. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped BigOperators Topology InnerProductSpace BoundedContinuousFunction ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private log_potentialResolvent_properties from PeriodicAcoustic.PhysicalConstantPotentialLimitDrift

/-- On a compact energy range, some fixed phase has a common lower bound
on a neighborhood of each energy. -/
theorem class201_compact_panel_operator_lower_bound_locally {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : ι → ℝ → H →L[ℂ] H)
    (hF : ∀ j, Continuous (F j)) {W : Set ℝ} (hW : IsCompact W)
    (hsep : ∀ E ∈ W, ∃ j, IsUnit (F j E)) :
    ∃ ε > 0, ∀ E ∈ W, ∃ j, ∀ᶠ e in 𝓝 E,
      ∀ f : H, ε*‖f‖ ≤ ‖F j e f‖ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,zero_lt_one,fun E h => False.elim h⟩
  have hl (E : W) : ∃ j ε, 0 < ε ∧ ∀ᶠ e in 𝓝 E.1, ∀ f : H, ε*‖f‖ ≤ ‖F j e f‖ := by
    obtain ⟨j,hj⟩ := hsep E E.2
    obtain ⟨ε,hε,h⟩ := eventually_operator_lower_bound (hF j).continuousAt hj
    exact ⟨j,ε,hε,h⟩
  choose J ε hε hloc using hl
  choose U hU ho hself using fun E => eventually_nhds_iff.mp (hloc E)
  obtain ⟨Ufin,hfin⟩ := hW.elim_finite_subcover U ho (fun e he => mem_iUnion.mpr ⟨⟨e,he⟩,hself ⟨e,he⟩⟩)
  obtain ⟨e,he⟩ := hne
  have hcover (E : ℝ) (hE : E ∈ W) := mem_iUnion₂.mp (hfin hE)
  obtain ⟨x,hx,_⟩ := hcover e he
  obtain ⟨z,_,hz⟩ := Ufin.exists_min_image ε ⟨x,hx⟩
  refine ⟨ε z,hε z,fun E hE => ?_⟩
  obtain ⟨p,hp,hpU⟩ := hcover E hE
  have hUp : ∀ᶠ e in 𝓝 E, e ∈ U p := (ho p).mem_nhds hpU
  refine ⟨J p, hUp.mono fun e he f => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hz p hp) (norm_nonneg _)).trans (hU p e he f)

/-- A finite phase panel of negative increment resolvents with empty
joint spectrum has one uniform positive drift constant on a bounded
normalized energy corridor. The choice of phase may vary with energy. -/
theorem class201_physical_limit_panel_right_drop
    {ι : Type*} [Fintype ι] (P : Field) (hP : BoundedField P)
    (hPs : ∀ x i j, P x i j = P x j i) (hPSD : RealElliptic P 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R : ∀ j, IncrementGraphResolvent P (k j) b₀)
    (hsep : IncrementPanelSeparates R)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ d > 0, ∀ {K : Set ℂ} (_ : ∀ z ∈ K, 0 ≤ z.re)
      (f : ι → K →ᵇ (CellL2 →L[ℂ] CellL2))
      (_ : ∀ j, f j ∈ closure (boundedPotentialAffineResolventCurves P hP (k j) K a b M W₀))
      (t : ℝ) (_ : (Real.exp t : ℂ) ∈ interior K) (ν₀ : ℂ),
      0 < ν₀.re → normalizedResolventEnergy t ν₀ ≤ C →
      (∀ j, End.HasEigenvalue (axialLogResolvent (f j) t).toLinearMap ν₀) →
      ∃ W ∈ 𝓝 ν₀, ∀ᶠ u : ℝ in 𝓝[>] t, ∀ ν ∈ W,
        (∀ j, End.HasEigenvalue (axialLogResolvent (f j) u).toLinearMap ν) →
        normalizedResolventEnergy u ν ≤ normalizedResolventEnergy t ν₀ - d*(u-t) := by
  let F (j : ι) (E : ℝ) : CellL2 →L[ℂ] CellL2 := 1 - ((E+b₀ : ℝ) : ℂ) • (R j).physical
  have hFc (j : ι) : Continuous (F j) := continuous_const.sub
    ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).smul continuous_const)
  obtain ⟨ε,hε,hgap⟩ := class201_compact_panel_operator_lower_bound_locally F hFc
    (isCompact_Icc (a := (0 : ℝ)) (b := C)) (fun E hE => hsep E hE.1)
  let L := 1 + (C+1+b₀) * (∑ j, ‖(R j).graph‖)
  have hL : 0 < L := by
    have hsum : 0 ≤ ∑ j, ‖(R j).graph‖ := Finset.sum_nonneg fun i _ => norm_nonneg ((R i).graph)
    dsimp [L]
    positivity
  let d := (b₀ * ε^2 / L) / axialPotentialUniformDriftDenominator a b M W₀ / 2
  have hd : 0 < d := by
    exact half_pos (div_pos (by positivity) (axialPotentialUniformDriftDenominator_pos a b M W₀))
  refine ⟨d,hd,?_⟩
  intro K hK f hf t ht ν₀ hν₀ hcap hE
  let μ := normalizedResolventEnergy t ν₀
  have hμ : 0 < μ := div_pos (Real.exp_pos _) hν₀
  obtain ⟨j,hj⟩ := hgap μ ⟨hμ.le,hcap⟩
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hj
  let ρ' := min ρ (min 1 (μ/2))
  have hρ' : 0 < ρ' := lt_min hρ (lt_min zero_lt_one (half_pos hμ))
  have hball' : Metric.ball μ ρ' ⊆ Metric.ball μ ρ := Metric.ball_subset_ball (min_le_left _ _)
  have hgraph (E : ℝ) (hEρ : E ∈ Metric.ball μ ρ') : 1 + |E+b₀| * ‖(R j).graph‖ ≤ L := by
    classical
    have hnear : |E-μ| < ρ' := by simpa only [Metric.mem_ball, Real.dist_eq] using hEρ
    have hcap' : μ ≤ C := hcap
    have hsmall : ρ' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hpos : 0 ≤ E := by
      have hhalf : ρ' ≤ μ/2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [(abs_lt.mp hnear).1,hhalf,hμ]
    rw [abs_of_nonneg (add_nonneg hpos hb₀.le)]
    have hbound : E+b₀ ≤ C+1+b₀ := by linarith only [(abs_lt.mp hnear).2,hsmall,hcap']
    have hsum : ‖(R j).graph‖ ≤ ∑ i, ‖(R i).graph‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg ((R i).graph)) (Finset.mem_univ j)
    exact add_le_add (le_refl (1 : ℝ)) (mul_le_mul hbound hsum (norm_nonneg ((R j).graph)) (by positivity))
  obtain ⟨W,hW,hdrift⟩ := class201_limit_resolvent_eventually_right_drop P hP hPs hPSD
    (k j) hK ha hb hM (hf j) ht hν₀ (hE j) hb₀ (R j) hε hL hρ'
    (fun E hEρ => hball (hball' hEρ)) hgraph
  exact ⟨W,hW,hdrift.mono fun u hu ν hν hνE => hu ν hν (hνE j)⟩

/-- In the original positive parameter, a sufficiently long logarithmic
corridor excludes persistence of a limiting common physical eigenvalue. -/
theorem class201_physical_limit_panel_nonpersistence
    {ι : Type*} [Fintype ι] (j₀ : ι) (P : Field) (hP : BoundedField P)
    (hPs : ∀ x i j, P x i j = P x j i) (hPSD : RealElliptic P 0) (k : ι → Phase)
    {b₀ : ℝ} (hb₀ : 0 < b₀) (R : ∀ j, IncrementGraphResolvent P (k j) b₀)
    (hsep : IncrementPanelSeparates R)
    {a b M W₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ d > 0, ∀ {K : Set ℂ} (_ : ∀ z ∈ K, 0 ≤ z.re)
      (f : ι → K →ᵇ (CellL2 →L[ℂ] CellL2))
      (_ : ∀ j, f j ∈ closure (boundedPotentialAffineResolventCurves P hP (k j) K a b M W₀))
      (L U s E : ℝ) (_ : ∀ t ∈ Icc L U, (Real.exp t : ℂ) ∈ interior K)
      (_ : 0 < s) (_ : Real.log s ∈ Ioo L U) (_ : b ≤ E)
      (_ : E/s < C) (_ : E/s < d*(U-Real.log s)),
      ¬ (∀ W ∈ 𝓝 ((E : ℂ)⁻¹), ∀ᶠ u : ℝ in 𝓝 s, ∃ ν ∈ W, ν ≠ 0 ∧
        ∀ j, End.HasEigenvalue (extendBoundedCurve (f j) (u : ℂ)).toLinearMap ν) := by
  obtain ⟨d,hd,hdrift⟩ := class201_physical_limit_panel_right_drop P hP hPs hPSD k hb₀ R hsep
    (W₀ := W₀) ha hb hM hC
  refine ⟨d,hd,?_⟩
  intro K hK f hf L U s E hbox hs ht he hEC hLen
  have hlabel : axialLogSpectralLabel (Real.log s,E/s) = (E : ℂ)⁻¹ := by
    simp only [axialLogSpectralLabel, Real.exp_neg, Real.exp_log hs]
    push_cast
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hEC' : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb.trans_le he).ne'
    field_simp
  have hlogE : b*Real.exp (-Real.log s) ≤ E/s := by
    rw [Real.exp_neg,Real.exp_log hs,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right he hs.le
  intro hp
  apply class201_log_panel_nonpersistence_of_bounded_finite_drift
    (fun j => axialLogResolvent (f j)) j₀ hb hd
    (fun j t ht => log_potentialResolvent_properties P hP hPs hPSD (k j) hK ha hb (hf j) (hbox t ht))
    (fun t ht => hdrift hK f hf t (hbox t ht)) ht hlogE hEC hLen
  intro W hW
  have hexp : Tendsto Real.exp (𝓝 (Real.log s)) (𝓝 s) := by
    simpa only [Real.exp_log hs] using (Real.continuous_exp.continuousAt (x := Real.log s)).tendsto
  exact hexp.eventually (hp W (hlabel ▸ hW))

end PeriodicAcoustic
