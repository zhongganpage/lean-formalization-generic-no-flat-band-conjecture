import PeriodicAcoustic.LocalQuantitativeSpectralCollision
import PeriodicAcoustic.PhysicalAxialNonpersistence
import PeriodicAcoustic.PhysicalResolventClearance

/-! Local power-law near-collision bounds for the paired physical axial
limit curves. The finite-corridor argument supplies nonpersistence. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace PeriodicAcoustic

/-- The paired data space is the product of the two physical curve closures. -/
def axialLimitResolventPairs (j : Fin 3) (K : Set ℂ) (a M : ℝ) :
    Set ((K →ᵇ (CellL2 →L[ℂ] CellL2)) × (K →ᵇ (CellL2 →L[ℂ] CellL2))) :=
  closure (boundedAxialResolventCurves j 0 K a M) ×ˢ
    closure (boundedAxialResolventCurves j (axialComparisonPhase j) K a M)

/-- On nonnegative energies, changing from energy to the shifted resolvent
label never increases distances. -/
theorem norm_shiftedResolventLabel_sub_le {E F : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) :
    ‖shiftedResolventLabel E - shiftedResolventLabel F‖ ≤ |E-F| := by
  have he : 0 < E+1 := add_pos_of_nonneg_of_pos hE zero_lt_one
  have hf : 0 < F+1 := add_pos_of_nonneg_of_pos hF zero_lt_one
  have heq : (E+1)⁻¹ - (F+1)⁻¹ = (F-E)/((E+1)*(F+1)) := by
    field_simp [he.ne',hf.ne']
    ring
  have hden : 1 ≤ (E+1)*(F+1) := by nlinarith only [hE,hF,mul_nonneg hE hF]
  calc
    _ = |(E+1)⁻¹-(F+1)⁻¹| := by
      simp only [shiftedResolventLabel,← Complex.ofReal_one,← Complex.ofReal_add,
        ← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    _ = |F-E|/((E+1)*(F+1)) := by rw [heq,abs_div,abs_of_pos (mul_pos he hf)]
    _ ≤ |F-E| := div_le_self (abs_nonneg _) hden
    _ = |E-F| := abs_sub_comm _ _

/-- The physical axial limit curves have a uniform local near-label measure
bound. The logarithmic corridor hypotheses are those already used for the
exact collision count. -/
theorem eventually_local_axial_limit_nearEigenvalue_volume_le
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (x : axialLimitResolventPairs j K a M)
    {L U C s E : ℝ} (hbox : ∀ u ∈ Icc L U, (Real.exp u : ℂ) ∈ interior K)
    (hs : 0 < s) (ht : Real.log s ∈ Ioo L U) (hE : 0 ≤ E) (hEC : (E+1)/s < C)
    (hLength : (E+1)/s < axialLimitCommonDriftRate a M*(U-Real.log s)) :
    ∃ (α β D γ δ : ℝ) (Z : Set ℂ), s ∈ Ioo α β ∧ 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      Z ∈ 𝓝 (shiftedResolventLabel E) ∧
      ∀ᶠ y : axialLimitResolventPairs j K a M in 𝓝 x, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo α β | ∃ v ∈ Z, ∃ w ∈ Z, ‖v-w‖ ≤ ε ∧
          End.HasEigenvalue (extendBoundedCurve y.1.1 (t : ℂ)).toLinearMap v ∧
          End.HasEigenvalue (extendBoundedCurve y.1.2 (t : ℂ)).toLinearMap w} ≤
          ENNReal.ofReal (D * ε^γ) := by
  let X := axialLimitResolventPairs j K a M
  let T (y : X) := extendBoundedCurve y.1.1
  let S (y : X) := extendBoundedCurve y.1.2
  let B := axialStiffnessField j
  let hB := axialStiffnessField_bounded j
  let hBs := axialStiffnessField_symmetric j
  let k := axialComparisonPhase j
  have hT (y : X) : y.1.1 ∈ closure (symmetricAffineResolventCurves B hB 0 K a) :=
    closure_mono (boundedAxialResolventCurves_subset j 0 hK a M) y.property.1
  have hS (y : X) : y.1.2 ∈ closure (symmetricAffineResolventCurves B hB k K a) :=
    closure_mono (boundedAxialResolventCurves_subset j k hK a M) y.property.2
  have hsK : (s : ℂ) ∈ interior K := by
    simpa only [Real.exp_log hs] using hbox _ (Ioo_subset_Icc_self ht)
  have hcT (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry T) (x,z) := by
    have hc : Continuous (fun p : X × ℂ => (p.1.1.1,p.2)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.1 hz).tendsto.comp (hc.continuousAt (x := (x,z))).tendsto
  have hcS (z : ℂ) (hz : z ∈ interior K) : ContinuousAt (Function.uncurry S) (x,z) := by
    have hc : Continuous (fun p : X × ℂ => (p.1.1.2,p.2)) :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact (continuousAt_uncurry_extendBoundedCurve x.1.2 hz).tendsto.comp (hc.continuousAt (x := (x,z))).tendsto
  have hμ : shiftedResolventLabel E ≠ 0 := inv_ne_zero (by
    exact_mod_cast (add_pos_of_nonneg_of_pos hE zero_lt_one).ne')
  obtain ⟨hkT,hsT,_,_⟩ := real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure
    B hB hBs 0 ha (hT x) (interior_subset hsK)
  obtain ⟨hkS,hsS,_,_⟩ := real_properties_extendBoundedCurve_of_symmetricAffineResolventCurves_closure
    B hB hBs k ha (hS x) (interior_subset hsK)
  exact eventually_local_operator_nearEigenvalue_volume_le T S x s (shiftedResolventLabel E) hμ
    isOpen_interior hsK hcT hcS
    (Eventually.of_forall (fun y => differentiableOn_symmetricAffineResolventCurves_closure B hB hBs 0 ha (hT y)))
    (Eventually.of_forall (fun y => differentiableOn_symmetricAffineResolventCurves_closure B hB hBs k ha (hS y)))
    hkT hkS hsT hsS (axial_limit_nonpersistence_of_finite_corridor j hK ha hM x.property.1 x.property.2
      hbox hs ht hE hEC hLength)

/-- Local measure bound in the unshifted energy variable. Each of the two
resolvents may have a different energy within ε of the central energy in
the local window. Their energy labels are within 2ε of one another. -/
theorem eventually_local_axial_limit_nearEnergy_volume_le
    (j : Fin 3) {K : Set ℂ} (hK : ∀ z ∈ K, 0 ≤ z.re) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (x : axialLimitResolventPairs j K a M)
    {L U C s E : ℝ} (hbox : ∀ u ∈ Icc L U, (Real.exp u : ℂ) ∈ interior K)
    (hs : 0 < s) (ht : Real.log s ∈ Ioo L U) (hE : 0 ≤ E) (hEC : (E+1)/s < C)
    (hLength : (E+1)/s < axialLimitCommonDriftRate a M*(U-Real.log s)) :
    ∃ α β η D γ δ : ℝ, s ∈ Ioo α β ∧ 0 < η ∧ 0 < D ∧ 0 < γ ∧ 0 < δ ∧
      ∀ᶠ y : axialLimitResolventPairs j K a M in 𝓝 x, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo α β | ∃ e, |e-E| < η ∧ ∃ e₀ ≥ 0, ∃ e₁ ≥ 0,
          |e₀-e| ≤ ε ∧ |e₁-e| ≤ ε ∧
          End.HasEigenvalue (extendBoundedCurve y.1.1 (t : ℂ)).toLinearMap (shiftedResolventLabel e₀) ∧
          End.HasEigenvalue (extendBoundedCurve y.1.2 (t : ℂ)).toLinearMap (shiftedResolventLabel e₁)} ≤
          ENNReal.ofReal (D * ε^γ) := by
  obtain ⟨α,β,D,γ,δ,Z,hsαβ,hD,hγ,hδ,hZ,hmeasure⟩ :=
    eventually_local_axial_limit_nearEigenvalue_volume_le j hK ha hM x hbox hs ht hE hEC hLength
  have hlabel : ContinuousAt shiftedResolventLabel E := by
    have he : (E : ℂ)+1 ≠ 0 := by exact_mod_cast (add_pos_of_nonneg_of_pos hE zero_lt_one).ne'
    exact (Complex.continuous_ofReal.continuousAt.add continuousAt_const).inv₀ he
  obtain ⟨r,hr,hrZ⟩ := Metric.mem_nhds_iff.mp (hlabel.tendsto.eventually hZ)
  let η := r/2
  let δ' := min (δ/2) η
  refine ⟨α,β,η,D*2^γ,γ,δ',hsαβ,half_pos hr,mul_pos hD (Real.rpow_pos_of_pos two_pos _),hγ,
    lt_min (half_pos hδ) (half_pos hr),?_⟩
  filter_upwards [hmeasure] with y hy
  intro ε hε
  have hε' : 2*ε ∈ Ioo 0 δ := ⟨mul_pos two_pos hε.1,by
    have h := hε.2.trans_le (min_le_left (δ/2) η)
    linarith only [h]⟩
  have hsub : {t ∈ Ioo α β | ∃ e, |e-E| < η ∧ ∃ e₀ ≥ 0, ∃ e₁ ≥ 0,
      |e₀-e| ≤ ε ∧ |e₁-e| ≤ ε ∧
      End.HasEigenvalue (extendBoundedCurve y.1.1 (t : ℂ)).toLinearMap (shiftedResolventLabel e₀) ∧
      End.HasEigenvalue (extendBoundedCurve y.1.2 (t : ℂ)).toLinearMap (shiftedResolventLabel e₁)} ⊆
      {t ∈ Ioo α β | ∃ v ∈ Z, ∃ w ∈ Z, ‖v-w‖ ≤ 2*ε ∧
      End.HasEigenvalue (extendBoundedCurve y.1.1 (t : ℂ)).toLinearMap v ∧
      End.HasEigenvalue (extendBoundedCurve y.1.2 (t : ℂ)).toLinearMap w} := by
    rintro t ⟨ht',e,he,e₀,he₀,e₁,he₁,h₀,h₁,hp₀,hp₁⟩
    have hz (e' : ℝ) (he' : |e'-e| ≤ ε) : shiftedResolventLabel e' ∈ Z := by
      apply hrZ
      rw [Metric.mem_ball,Real.dist_eq]
      have htri := abs_sub_le e' e E
      have hεη := hε.2.trans_le (min_le_right (δ/2) η)
      dsimp only [η] at he hεη
      linarith only [htri,he',he,hεη]
    have hclose := (norm_shiftedResolventLabel_sub_le he₀ he₁).trans (abs_sub_le e₀ e e₁)
    rw [abs_sub_comm e e₁] at hclose
    exact ⟨ht',_,hz e₀ h₀,_,hz e₁ h₁,by linarith only [hclose,h₀,h₁],hp₀,hp₁⟩
  refine (measure_mono hsub).trans ?_
  have h := hy (2*ε) hε'
  rwa [Real.mul_rpow (by norm_num) hε.1.le,← mul_assoc] at h

end PeriodicAcoustic
