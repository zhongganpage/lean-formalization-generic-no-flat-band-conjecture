import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Exact phase unfolding with multiplicity for channel sums. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PeriodicAcoustic.Class44

/-- Summing all integer channels and integrating over one phase period
is exactly integration in the unfolded momentum. -/
theorem lintegral_foldedChannelSum_eq {p : ℝ} (hp : 0 < p)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b in Ioc 0 p, ∑' n : ℤ, f (b+p*(n:ℝ))) = ∫⁻ q, f q := by
  let Z := AddSubgroup.zmultiples p
  let φ (n : ℤ) : Z := ⟨n • p, ⟨n,rfl⟩⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_,?_⟩
    · intro i j h
      have he := congrArg (fun z : Z => (z : ℝ)) h
      have he' : (i:ℝ)*p = (j:ℝ)*p := by simpa [φ,zsmul_eq_mul] using he
      exact_mod_cast (mul_right_cancel₀ hp.ne' he')
    · intro m
      obtain ⟨n,hn⟩ := m.property
      exact ⟨n,Subtype.ext hn⟩
  let e := Equiv.ofBijective φ hφ
  have hD : IsAddFundamentalDomain Z (Ioc 0 p) (volume : Measure ℝ) := by
    simpa only [Z,zero_add] using isAddFundamentalDomain_Ioc hp 0
  have hMeas (n : ℤ) : Measurable (fun b : ℝ => f (b+p*(n:ℝ))) :=
    hf.comp (measurable_id.add measurable_const)
  rw [lintegral_tsum (fun n => (hMeas n).aemeasurable)]
  calc
    _ = ∑' n : ℤ, ∫⁻ b in Ioc 0 p, f (e n +ᵥ b) := by
      apply tsum_congr
      intro n
      congr 1
      funext b
      congr 1
      change b+p*(n:ℝ) = n • p+b
      rw [zsmul_eq_mul]
      ring
    _ = ∑' n : Z, ∫⁻ b in Ioc 0 p, f (n +ᵥ b) :=
      e.tsum_eq (fun n : Z => ∫⁻ b in Ioc 0 p, f (n +ᵥ b))
    _ = _ := (hD.lintegral_eq_tsum'' f).symm

/-- The phase-box average before normalization unfolds to the real
first momentum and one period of the last phase. -/
theorem lintegral_foldedChannelSum_prod_eq {p : ℝ} (hp : 0 < p)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b : ℝ × ℝ, ∑' n : ℤ, f (b.1+p*(n:ℝ),b.2)
      ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) =
    ∫⁻ q, ∫⁻ c in Ioc 0 p, f (q,c) := by
  have hFold : Measurable (fun b : ℝ × ℝ => ∑' n : ℤ, f (b.1+p*(n:ℝ),b.2)) :=
    Measurable.tsum fun n => hf.comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
  rw [lintegral_prod_symm' _ hFold]
  calc
    _ = ∫⁻ c in Ioc 0 p, ∫⁻ q, f (q,c) :=
      lintegral_congr fun c => lintegral_foldedChannelSum_eq hp _ (hf.comp (measurable_id.prodMk measurable_const))
    _ = _ := (lintegral_lintegral_swap (μ := (volume : Measure ℝ))
      (ν := volume.restrict (Ioc 0 p)) (f := fun q c => f (q,c)) hf.aemeasurable).symm

end PeriodicAcoustic.Class44
