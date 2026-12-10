import PeriodicAcoustic.QuantitativeOperatorResultant

/-! Uniform local near-collision bounds for holomorphic compact-operator
curves, with finite spectral clusters around the reference label. -/

noncomputable section

open Set Filter Module MeasureTheory
open scoped Topology

namespace PeriodicAcoustic

private theorem localUniformlyOn_of_jointContinuousAt {X : Type*} [TopologicalSpace X]
    {D : X → ℂ → ℂ} {x : X} {V : Set ℂ} (hV : IsOpen V)
    (hD : ∀ z ∈ V, ContinuousAt (Function.uncurry D) (x,z)) :
    TendstoLocallyUniformlyOn D (D x) (𝓝 x) V := by
  rw [hV.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  rw [← nhds_prod_eq]
  let J (p : X × ℂ) := (x,p.2)
  have hJ : ContinuousAt J (x,z) := continuousAt_const.prodMk continuousAt_snd
  have h₀ : ContinuousAt (Function.uncurry D ∘ J) (x,z) := by
    have hd : ContinuousAt (Function.uncurry D) (J (x,z)) := hD z hz
    exact hd.comp hJ
  exact (h₀.tendsto.prodMk_nhds (hD z hz).tendsto).mono_right (nhds_le_uniformity _)

set_option maxHeartbeats 650000 in
/-- A nonpersistent common eigenvalue of two holomorphic operator curves
has a neighborhood with a uniform power-law bound for nearby spectral
labels. The estimate is uniform over the nearby underlying data. -/
theorem eventually_local_operator_nearEigenvalue_volume_le
    {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T U : X → ℂ → H →L[ℂ] H) (x : X) (s : ℝ) (μ : ℂ) (hμ : μ ≠ 0)
    {V : Set ℂ} (hV : IsOpen V) (hs : (s : ℂ) ∈ V)
    (hcT : ∀ z ∈ V, ContinuousAt (Function.uncurry T) (x,z))
    (hcU : ∀ z ∈ V, ContinuousAt (Function.uncurry U) (x,z))
    (haT : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (T y) V)
    (haU : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (U y) V)
    (hkT : IsCompactOperator (T x s)) (hkU : IsCompactOperator (U x s))
    (hsT : IsSelfAdjoint (T x s)) (hsU : IsSelfAdjoint (U x s))
    (hnon : ¬ (∀ A ∈ 𝓝 μ, ∀ᶠ t : ℝ in 𝓝 s,
      ∃ ν ∈ A, ν ≠ 0 ∧ End.HasEigenvalue (T x t).toLinearMap ν ∧
        End.HasEigenvalue (U x t).toLinearMap ν)) :
    ∃ (a b C γ δ : ℝ) (Z : Set ℂ), s ∈ Ioo a b ∧ 0 < C ∧ 0 < γ ∧ 0 < δ ∧ Z ∈ 𝓝 μ ∧
      ∀ᶠ y in 𝓝 x, ∀ ε ∈ Ioo 0 δ,
        volume {t ∈ Ioo a b | ∃ v ∈ Z, ∃ w ∈ Z, ‖v-w‖ ≤ ε ∧
          End.HasEigenvalue (T y (t : ℂ)).toLinearMap v ∧ End.HasEigenvalue (U y (t : ℂ)).toLinearMap w} ≤
          ENNReal.ofReal (C * ε^γ) := by
  obtain ⟨d,L,hL,hd,hquant,hreverse⟩ :=
    exists_quantitative_holomorphic_operator_resultant (T x s) (U x s) hμ hkT hkU hsT hsU
  let B (p : X × ℂ) := (T p.1 p.2,U p.1 p.2)
  let D (y : X) (z : ℂ) := d (B (y,z))
  have hBc (z : ℂ) (hz : z ∈ V) : ContinuousAt B (x,z) := (hcT z hz).prodMk (hcU z hz)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := mem_nhds_prod_iff.mp ((hBc s hs).tendsto.eventually hd.eventually_analyticAt)
  obtain ⟨W,hW,hWo,hsW⟩ := mem_nhds_iff.mp (inter_mem hQ (hV.mem_nhds hs))
  have hD : ∀ᶠ y in 𝓝 x, DifferentiableOn ℂ (D y) W := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ P from hP,haT,haU] with y hy hyT hyU
    intro z hz
    have hzV : z ∈ V := (hW hz).2
    have hd' : DifferentiableAt ℂ d (T y z,U y z) :=
      (hPQ (show (y,z) ∈ P ×ˢ Q from ⟨hy,(hW hz).1⟩)).differentiableAt
    exact (hd'.comp z ((hyT.differentiableAt (hV.mem_nhds hzV)).prodMk
      (hyU.differentiableAt (hV.mem_nhds hzV)))).differentiableWithinAt
  have hconv : TendstoLocallyUniformlyOn D (D x) (𝓝 x) W := by
    apply localUniformlyOn_of_jointContinuousAt hWo
    intro z hz
    exact (hPQ ⟨mem_of_mem_nhds hP,(hW hz).1⟩).continuousAt.comp (hBc z (hW hz).2)
  have hne : ¬ ∀ᶠ z in 𝓝 (s : ℂ), D x z = 0 := by
    intro hz
    apply hnon
    intro A hA
    have hc : ContinuousAt (fun t : ℝ => (x,(t : ℂ))) s :=
      continuousAt_const.prodMk Complex.continuous_ofReal.continuousAt
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually hz,
      hc.tendsto.eventually ((hBc s hs).tendsto.eventually (hreverse A hA))] with t ht here
    exact here ht
  obtain ⟨a₀,b₀,C,γ,δ,hab,hC,hγ,hδ,hmeasure⟩ :=
    eventually_local_holomorphic_sublevel_bound hWo hsW hD hconv hne
  have hBc' : ContinuousAt (B ∘ (Prod.fst : (X × ℂ) × (ℂ × ℂ) → X × ℂ)) ((x,(s : ℂ)),(μ,μ)) := by
    have hB₀ : ContinuousAt B ((Prod.fst : (X × ℂ) × (ℂ × ℂ) → X × ℂ) ((x,(s : ℂ)),(μ,μ))) := hBc s hs
    exact hB₀.comp continuousAt_fst
  have hquant' : ∀ᶠ p : (X × ℂ) × (ℂ × ℂ) in 𝓝 ((x,(s : ℂ)),(μ,μ)),
      End.HasEigenvalue (T p.1.1 p.1.2).toLinearMap p.2.1 →
      End.HasEigenvalue (U p.1.1 p.1.2).toLinearMap p.2.2 →
        ‖D p.1.1 p.1.2‖ ≤ L * ‖p.2.1-p.2.2‖ :=
    (hBc'.prodMk continuousAt_snd).tendsto.eventually hquant
  obtain ⟨Xz,hXz,Zs,hZs,hXZ⟩ := mem_nhds_prod_iff.mp hquant'
  obtain ⟨X₀,hX₀,J₀,hJ₀,hXJ⟩ := mem_nhds_prod_iff.mp hXz
  obtain ⟨Z₀,hZ₀,Z₁,hZ₁,hZZ⟩ := mem_nhds_prod_iff.mp hZs
  have hsJ : Complex.ofReal ⁻¹' J₀ ∈ 𝓝 s :=
    Complex.continuous_ofReal.continuousAt.tendsto.eventually hJ₀
  obtain ⟨a,b,hsab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hsJ (Ioo_mem_nhds hab.1 hab.2))
  refine ⟨a,b,C*L^γ,γ,δ/L,Z₀∩Z₁,hsab,mul_pos hC (Real.rpow_pos_of_pos hL _),hγ,div_pos hδ hL,
    inter_mem hZ₀ hZ₁,?_⟩
  filter_upwards [show ∀ᶠ y in 𝓝 x, y ∈ X₀ from hX₀,hmeasure] with y hy hyMeasure
  intro ε hε
  have hε' : L*ε ∈ Ioo 0 δ := ⟨mul_pos hL hε.1,by rw [mul_comm]; exact (lt_div_iff₀ hL).mp hε.2⟩
  have hset : {t ∈ Ioo a b | ∃ v ∈ Z₀∩Z₁, ∃ w ∈ Z₀∩Z₁, ‖v-w‖ ≤ ε ∧
      End.HasEigenvalue (T y (t : ℂ)).toLinearMap v ∧ End.HasEigenvalue (U y (t : ℂ)).toLinearMap w} ⊆
      {t ∈ Ioo a₀ b₀ | ‖D y (t : ℂ)‖ ≤ L*ε} := by
    rintro t ⟨ht,v,hv,w,hw,hdist,hT,hU'⟩
    have htJ : (t : ℂ) ∈ J₀ := (hsub ht).1
    have hp : ((y,(t : ℂ)),(v,w)) ∈ Xz ×ˢ Zs := ⟨hXJ ⟨hy,htJ⟩,hZZ ⟨hv.1,hw.2⟩⟩
    have htest := hXZ hp hT hU'
    exact ⟨(hsub ht).2,htest.trans (mul_le_mul_of_nonneg_left hdist hL.le)⟩
  refine (measure_mono hset).trans ?_
  have hb := hyMeasure (L*ε) hε'
  rwa [Real.mul_rpow hL.le hε.1.le,← mul_assoc] at hb

end PeriodicAcoustic
