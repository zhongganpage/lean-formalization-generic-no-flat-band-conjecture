import PeriodicAcoustic.AxialProfileWronskian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Physical one-dimensional weak Sturm–Liouville modes with twisted
endpoint conditions. Dirichlet primitive tests recover the flux, and one
affine test recovers its twisted endpoint condition. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace PeriodicAcoustic

/-- The weak form in physical coordinates on one cell. The value `u` has
integrable weak derivative `g` by its primitive representation. The weak
equation is tested bilinearly against continuously differentiable functions
with reciprocal twist. For unit `z` these are the conjugates of the usual
same-twist test functions. -/
def AxialCellWeakMode (b ρ : ℝ → ℝ) (E : ℝ) (z : ℂ) : Prop :=
  ∃ u g : ℝ → ℂ, Continuous u ∧ IntervalIntegrable g volume 0 1 ∧
    (∀ t ∈ Icc (0 : ℝ) 1, u t = u 0 + ∫ s in 0..t, g s) ∧
    (∃ t ∈ Icc (0 : ℝ) 1, u t ≠ 0) ∧ u 1 = z * u 0 ∧
    ∀ (φ dφ : ℝ → ℂ), Continuous dφ → (∀ t, HasDerivAt φ (dφ t) t) → φ 1 * z = φ 0 →
      (∫ t in (0 : ℝ)..1, (b t : ℂ) * g t * dφ t) =
        ∫ t in (0 : ℝ)..1, ((E : ℂ) * (ρ t : ℂ) * u t) * φ t

private theorem hasDerivAt_axial_primitive {g : ℝ → ℂ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, g x) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem axialCell_eq_const_of_zero_mean {r : ℝ → ℂ} (hr : IntervalIntegrable r volume 0 1)
    (htest : ∀ ψ : ℝ → ℂ, Continuous ψ → (∫ t in (0 : ℝ)..1, ψ t) = 0 →
      (∫ t in (0 : ℝ)..1, r t * ψ t) = 0) :
    r =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun _ => ∫ t in (0 : ℝ)..1, r t := by
  let c := ∫ t in (0 : ℝ)..1, r t
  have hInt := hr.sub (intervalIntegrable_const (c := c))
  apply (ae_eq_zero_of_integral_contDiff_smul_eq_zero hInt.1.locallyIntegrable ?_).mono
  · intro t ht
    exact sub_eq_zero.mp ht
  · intro v hv _
    let vC (t : ℝ) : ℂ := v t
    let m := ∫ t in (0 : ℝ)..1, vC t
    have hC : Continuous vC := Complex.continuous_ofReal.comp hv.continuous
    have hvm : (∫ t in (0 : ℝ)..1, vC t - m) = 0 := by
      rw [intervalIntegral.integral_sub (hC.intervalIntegrable _ _) intervalIntegrable_const]
      simp [m, intervalIntegral.integral_const]
    have hh := htest (fun t => vC t - m) (hC.sub continuous_const) hvm
    simp_rw [mul_sub] at hh
    rw [intervalIntegral.integral_sub (hr.mul_continuousOn hC.continuousOn)
      (hr.mul_const m), intervalIntegral.integral_mul_const] at hh
    change (∫ t in (0 : ℝ)..1, r t * vC t) - c * m = 0 at hh
    have hsmul : (fun t => v t • (r t - c)) = fun t => (r t - c) * vC t := by
      funext t
      simp [vC, Complex.real_smul, mul_comm]
    rw [hsmul, ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hr.mul_continuousOn hC.continuousOn)
      ((hC.intervalIntegrable _ _).const_mul c),
      intervalIntegral.integral_const_mul]
    exact hh

/-- The weak form recovers a continuously differentiable value and flux on
the closed cell. No regularity beyond continuity of the positive stiffness
and the mass is needed in this one-dimensional argument. -/
theorem axialCellWeakMode_to_profileMode {b ρ : ℝ → ℝ} {E : ℝ} {z : ℂ}
    (hb : Continuous b) (hp : ∀ t, 0 < b t) (hρ : Continuous ρ) (hz : z ≠ 0)
    (hw : AxialCellWeakMode b ρ E z) :
    AxialProfileMode (fun t => (b t : ℂ)⁻¹) (fun t => -(E : ℂ) * (ρ t : ℂ)) z := by
  obtain ⟨u, g, hu, hg, hprim, hne, hu1, hweak⟩ := hw
  let B (t : ℝ) : ℂ := b t
  let F (t : ℝ) : ℂ := (E : ℂ) * (ρ t : ℂ) * u t
  let G (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, -F s
  let r (t : ℝ) : ℂ := B t * g t - G t
  let c := ∫ t in (0 : ℝ)..1, r t
  have hB : Continuous B := Complex.continuous_ofReal.comp hb
  have hF : Continuous F := (continuous_const.mul (Complex.continuous_ofReal.comp hρ)).mul hu
  have hG (t : ℝ) : HasDerivAt G (-F t) t := hasDerivAt_axial_primitive hF.neg t
  have hGc := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hPint : IntervalIntegrable (fun t => B t * g t) volume 0 1 :=
    hg.continuousOn_mul hB.continuousOn
  have hrint : IntervalIntegrable r volume 0 1 := hPint.sub (hGc.intervalIntegrable _ _)
  have hR : r =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun _ => c := by
    apply axialCell_eq_const_of_zero_mean hrint
    intro ψ hψ hψ0
    let φ (t : ℝ) : ℂ := ∫ s in (0 : ℝ)..t, ψ s
    have hφ (t : ℝ) : HasDerivAt φ (ψ t) t := hasDerivAt_axial_primitive hψ t
    have hφc := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = 0 := hψ0
    have h := hweak φ ψ hψ hφ (by rw [hφ0,hφ1,zero_mul])
    have hGψ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := 1) (u := G) (v := φ) (u' := fun t => -F t) (v' := ψ)
      hGc.continuousOn hφc.continuousOn (fun t _ => hG t) (fun t _ => hφ t)
      (hF.neg.intervalIntegrable _ _) (hψ.intervalIntegrable _ _)
    simp only [hφ0,hφ1,mul_zero,sub_zero,zero_sub,neg_mul,intervalIntegral.integral_neg,neg_neg] at hGψ
    unfold r
    simp_rw [sub_mul]
    change (∫ t in (0 : ℝ)..1, B t * g t * ψ t) = ∫ t in (0 : ℝ)..1, F t * φ t at h
    rw [intervalIntegral.integral_sub (hPint.mul_continuousOn hψ.continuousOn)
      ((hGc.intervalIntegrable _ _).mul_continuousOn hψ.continuousOn), h, hGψ, sub_self]
  let p (t : ℝ) : ℂ := G t + c
  have hp_deriv (t : ℝ) : HasDerivAt p (-F t) t := (hG t).add_const c
  have hpc : Continuous p := hGc.add continuous_const
  have hflux : (fun t => B t * g t) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] p := by
    filter_upwards [hR] with t ht
    change B t * g t - G t = c at ht
    exact (sub_eq_iff_eq_add.mp ht).trans (add_comm _ _)
  let d (t : ℝ) : ℂ := (B t)⁻¹ * p t
  have hB0 (t : ℝ) : B t ≠ 0 := Complex.ofReal_ne_zero.mpr (hp t).ne'
  have hd : Continuous d := (hB.inv₀ hB0).mul hpc
  have hgd : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] d := by
    filter_upwards [hflux] with t ht
    change g t = (B t)⁻¹ * p t
    rw [← ht, ← mul_assoc, inv_mul_cancel₀ (hB0 t), one_mul]
  have hu_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt u (d t) (Icc 0 1) t := by
    have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : u s = u 0 + ∫ x in (0 : ℝ)..s, d x := by
      rw [hprim s hs, intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      exact congrArg (u 0 + ·) (integral_congr_ae (hgd.filter_mono
        (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl))))
    exact ((hasDerivAt_axial_primitive hd t).const_add (u 0)).hasDerivWithinAt.congr
      (fun s hs => he s hs) (he t ht)
  have hp1 : p 1 = z * p 0 := by
    let φ (t : ℝ) : ℂ := 1 + (z⁻¹ - 1) * (t : ℂ)
    have hφ (t : ℝ) : HasDerivAt φ (z⁻¹ - 1) t := by
      simpa [φ] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_mul (z⁻¹-1)).const_add 1
    have hφc := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
    have hφ0 : φ 0 = 1 := by simp [φ]
    have hφ1 : φ 1 = z⁻¹ := by simp [φ]
    have h := hweak φ (fun _ => z⁻¹-1) continuous_const hφ (by rw [hφ0,hφ1,inv_mul_cancel₀ hz])
    have hleft : (∫ t in (0 : ℝ)..1, B t * g t * (z⁻¹-1)) =
        ∫ t in (0 : ℝ)..1, p t * (z⁻¹-1) := by
      rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
      exact integral_congr_ae (hflux.mono fun t ht => congrArg (· * (z⁻¹-1)) ht)
    change (∫ t in (0 : ℝ)..1, B t * g t * (z⁻¹-1)) = ∫ t in (0 : ℝ)..1, F t * φ t at h
    rw [hleft] at h
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := 1) (u := p) (v := φ) (u' := fun t => -F t) (v' := fun _ => z⁻¹-1)
      hpc.continuousOn hφc.continuousOn (fun t _ => hp_deriv t) (fun t _ => hφ t)
      (hF.neg.intervalIntegrable _ _) intervalIntegrable_const
    rw [h, hφ0,hφ1,mul_one] at hparts
    simp_rw [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add] at hparts
    have hboundary : p 1 * z⁻¹ - p 0 = 0 := by exact (add_left_inj (a := ∫ t in (0:ℝ)..1, F t * φ t)).mp (by simpa [add_comm] using hparts.symm)
    calc
      p 1 = (p 1 * z⁻¹) * z := by rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
      _ = z * p 0 := (congrArg (· * z) (sub_eq_zero.mp hboundary)).trans (mul_comm _ _)
  refine ⟨fun t => (u t,p t), ?_, ?_, Prod.ext hu1 hp1⟩
  · obtain ⟨t,ht,hnt⟩ := hne
    exact ⟨t,ht,fun h => hnt (congrArg Prod.fst h)⟩
  · intro t ht
    simpa only [axialProfileRhs, F, neg_mul] using (hu_deriv t ht).prodMk (hp_deriv t).hasDerivWithinAt

/-- Conversely, the flux formulation implies the physical weak equation,
including the trace terms, by integration by parts. -/
theorem axialCellWeakMode_of_profileMode {b ρ : ℝ → ℝ} {E : ℝ} {z : ℂ}
    (hb : Continuous b) (hp : ∀ t, 0 < b t) (hρ : Continuous ρ)
    (hm : AxialProfileMode (fun t => (b t : ℂ)⁻¹) (fun t => -(E : ℂ) * (ρ t : ℂ)) z) :
    AxialCellWeakMode b ρ E z := by
  obtain ⟨y, hn, hy, hy1⟩ := hm
  let F (t : ℝ) : ℝ := max 0 (min 1 t)
  have hF : Continuous F := continuous_const.max (continuous_const.min continuous_id)
  have hF01 (t : ℝ) : F t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F t = t := by simp [F,min_eq_right ht.2,max_eq_right ht.1]
  let u (t : ℝ) : ℂ := (y (F t)).1
  let p (t : ℝ) : ℂ := (y (F t)).2
  let g (t : ℝ) : ℂ := (b t : ℂ)⁻¹ * p t
  have hcy_cell : ContinuousOn y (Icc (0 : ℝ) 1) := fun t ht => (hy t ht).continuousWithinAt
  have hcy : Continuous (y ∘ F) := hcy_cell.comp_continuous hF hF01
  have huc : Continuous u := hcy.fst
  have hpc : Continuous p := hcy.snd
  have hb0 (t : ℝ) : (b t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp t).ne'
  have hgc : Continuous g := ((Complex.continuous_ofReal.comp hb).inv₀ hb0).mul hpc
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt u (g t) (Icc 0 1) t := by
    have h := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
    change HasDerivWithinAt (fun s => (y s).1) ((b t : ℂ)⁻¹ * (y t).2) (Icc 0 1) t at h
    rw [show (b t : ℂ)⁻¹ * (y t).2 = g t from by simp [g,p,he t ht]] at h
    exact h.congr (fun s hs => by simp [u,he s hs]) (by simp [u,he t ht])
  have hflux (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt p (-(E : ℂ) * (ρ t : ℂ) * u t) (Icc 0 1) t := by
    have h := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
    change HasDerivWithinAt (fun s => (y s).2) (-(E : ℂ) * (ρ t : ℂ) * (y t).1) (Icc 0 1) t at h
    rw [show (y t).1 = u t from by simp [u,he t ht]] at h
    exact h.congr (fun s hs => by simp [p,he s hs]) (by simp [p,he t ht])
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u t = u 0 + ∫ s in 0..t, g s := by
    have hi (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) t) : HasDerivWithinAt u (g s) (Ioi s) s := by
      have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1,hs.2.trans_le ht.2⟩
      exact ((hval s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 huc.continuousOn hi
      (hgc.intervalIntegrable _ _)]
    ring
  have hnu : ∃ t ∈ Icc (0 : ℝ) 1, u t ≠ 0 := by
    by_contra! hz
    obtain ⟨t,ht,hyt⟩ := hn
    have hd0 : HasDerivWithinAt u 0 (Icc 0 1) t :=
      (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℂ)).congr hz (hz t ht)
    have huniq := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht
    have hgt := (hval t ht).derivWithin huniq
    rw [hd0.derivWithin huniq] at hgt
    have hpt : p t = 0 := (mul_eq_zero.mp (show (b t : ℂ)⁻¹ * p t = 0 from hgt.symm)).resolve_left (inv_ne_zero (hb0 t))
    exact hyt (Prod.ext (by simpa [u,he t ht] using hz t ht) (by simpa [p,he t ht] using hpt))
  have hs₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hs₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hu1 : u 1 = z * u 0 := by simpa [u, he _ hs₀, he _ hs₁, smul_eq_mul] using congrArg Prod.fst hy1
  have hp1 : p 1 = z * p 0 := by simpa [p, he _ hs₀, he _ hs₁, smul_eq_mul] using congrArg Prod.snd hy1
  refine ⟨u,g,huc,hgc.intervalIntegrable _ _,hprim,hnu,hu1,?_⟩
  intro φ dφ hdφ hφ htrace
  have hφc := continuous_iff_continuousAt.mpr fun t => (hφ t).continuousAt
  have hW := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := 0) (b := 1) (u := p) (v := φ) (u' := fun t => -(E : ℂ) * (ρ t : ℂ) * u t) (v' := dφ)
    (by simpa only [uIcc_of_le zero_le_one] using hflux)
    (fun t _ => (hφ t).hasDerivWithinAt)
    (((continuous_const.mul (Complex.continuous_ofReal.comp hρ)).mul huc).intervalIntegrable _ _)
    (hdφ.intervalIntegrable _ _)
  have hleft (t : ℝ) : (b t : ℂ) * g t = p t := by
    unfold g
    rw [← mul_assoc, mul_inv_cancel₀ (hb0 t), one_mul]
  simp_rw [hleft]
  have hboundary : p 1 * φ 1 - p 0 * φ 0 = 0 := by
    apply sub_eq_zero.mpr
    rw [hp1, ← htrace]
    ring
  simpa only [hboundary, neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add, zero_add] using hW

/-- The weak and flux formulations have exactly the same mode energies. -/
theorem axialCellWeakMode_iff_profileMode {b ρ : ℝ → ℝ} {E : ℝ} {z : ℂ}
    (hb : Continuous b) (hp : ∀ t, 0 < b t) (hρ : Continuous ρ) (hz : z ≠ 0) :
    AxialCellWeakMode b ρ E z ↔
      AxialProfileMode (fun t => (b t : ℂ)⁻¹) (fun t => -(E : ℂ) * (ρ t : ℂ)) z :=
  ⟨axialCellWeakMode_to_profileMode hb hp hρ hz, axialCellWeakMode_of_profileMode hb hp hρ⟩

/-- Disjoint periodic and antiperiodic weak spectra for the same positive
continuous axial profile and continuous mass density. -/
theorem axialCellWeakMode_periodic_antiperiodic_disjoint (b ρ : ℝ → ℝ) (E : ℝ)
    (hb : Continuous b) (hp : ∀ t, 0 < b t) (hρ : Continuous ρ) :
    ¬ (AxialCellWeakMode b ρ E 1 ∧ AxialCellWeakMode b ρ E (-1)) := by
  rintro ⟨h₁,h₂⟩
  exact axialProfile_periodic_antiperiodic_disjoint b ρ E hb.continuousOn (fun t _ => hp t)
    hρ.continuousOn ⟨axialCellWeakMode_to_profileMode hb hp hρ one_ne_zero h₁,
      axialCellWeakMode_to_profileMode hb hp hρ (by norm_num) h₂⟩

end PeriodicAcoustic
