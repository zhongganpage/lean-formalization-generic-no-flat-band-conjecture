import PeriodicAcoustic.R053DirectionalReciprocal

/-! The second derivative and the two physical first-order equations
of a distributional directional kernel. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Remark053

attribute [local instance] circleHaarMeasureSpace

variable {d : Type*} [Fintype d]

/-- The distributional kernel has two weak directional derivatives.
The value and flux satisfy the exact first-order system in the periodic
gauge, before making any almost-everywhere orbit choices. -/
theorem directional_kernel_graph_system (ω : d → ℝ) (p τ : ℝ) (hτ : τ ≠ 0)
    (B DB V : BoundedTorusMultiplier d) (u : TorusL2 d)
    (hB : InDirectionalGraph ω B.l2 DB.l2)
    (hu : DistributionalDirectionalEquation ω p τ B DB V u)
    (c : ℝ) (hc : 0 < c) (hb : ∀ᵐ x ∂torusMeasure d, c ≤ ‖B.value x‖) :
    ∃ w du ddu dw : TorusL2 d,
      InDirectionalGraph ω u du ∧ InDirectionalGraph ω du ddu ∧
      InDirectionalGraph ω w dw ∧
      (∀ᵐ x ∂torusMeasure d, du x = (B.value x)⁻¹ * w x - shiftConstant p τ * u x) ∧
      (∀ᵐ x ∂torusMeasure d, dw x = V.value x * u x - shiftConstant p τ * w x) := by
  obtain ⟨w,hw,hv⟩ := regularize_directional_distribution ω p τ hτ B DB V u hu
  let q := shiftConstant p τ
  let R := B.reciprocal c hc hb
  let DR := ((R.times R).times DB).negative
  let v := B.prodL2 u
  let dv := w+DB.prodL2 u-q • v
  let dw := V.prodL2 u-q • w
  let du := R.prodL2 w-q • u
  have hR : InDirectionalGraph ω R.l2 DR.l2 := directionalGraph_reciprocal ω B DB hB c hc hb
  have hRu : R.prodL2 v = u := by
    apply Lp.ext
    filter_upwards [R.prodL2_ae v,B.prodL2_ae u,hb] with x hR' hV hx
    have hn : B.value x ≠ 0 := norm_pos_iff.mp (hc.trans_le hx)
    change R.prodL2 v x = u x
    change v x = _ at hV
    rw [hR',hV]
    change (B.value x)⁻¹ * (B.value x * u x) = u x
    rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  have hdu : InDirectionalGraph ω u du := by
    have h := directionalGraph_mul ω R DR hR (show InDirectionalGraph ω v dv from hv)
    rw [hRu] at h
    have hEq : R.prodL2 dv + DR.prodL2 v = du := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (R.prodL2 dv) (DR.prodL2 v),
        R.prodL2_ae dv,DR.prodL2_ae v,Lp.coeFn_sub (w+DB.prodL2 u) (q • v),
        Lp.coeFn_add w (DB.prodL2 u),DB.prodL2_ae u,Lp.coeFn_smul q v,B.prodL2_ae u,
        Lp.coeFn_sub (R.prodL2 w) (q • u),R.prodL2_ae w,Lp.coeFn_smul q u,hb]
        with x hsum hR' hDR hdv hdv' hDB hsmul hv' hdu' hRw hqu hbound
      have hn : B.value x ≠ 0 := norm_pos_iff.mp (hc.trans_le hbound)
      change (R.prodL2 dv + DR.prodL2 v : TorusL2 d) x = du x
      change dv x = _ at hdv
      change v x = _ at hv'
      change du x = _ at hdu'
      rw [hsum,Pi.add_apply,hR',hDR,hdv,Pi.sub_apply,hdv',Pi.add_apply,hDB,hsmul,
        Pi.smul_apply,smul_eq_mul,hv',hdu',Pi.sub_apply,hRw,hqu,Pi.smul_apply,smul_eq_mul]
      simp only [R,DR,BoundedTorusMultiplier.reciprocal,BoundedTorusMultiplier.times,
        BoundedTorusMultiplier.negative]
      field_simp [hn]
      ring
    rwa [hEq] at h
  have hddu := directionalGraph_sub ω
    (directionalGraph_mul ω R DR hR (show InDirectionalGraph ω w dw from hw))
    (directionalGraph_smul ω q hdu)
  refine ⟨w,du,_,dw,hdu,hddu,hw,?_,?_⟩
  · filter_upwards [Lp.coeFn_sub (R.prodL2 w) (q • u), R.prodL2_ae w,Lp.coeFn_smul q u]
      with x hx hr hs
    change du x = _ at hx
    rw [hx,Pi.sub_apply,hr,hs,Pi.smul_apply,smul_eq_mul]
    rfl
  · filter_upwards [Lp.coeFn_sub (V.prodL2 u) (q • w),V.prodL2_ae u,Lp.coeFn_smul q w]
      with x hx hv' hs
    change dw x = _ at hx
    rw [hx,Pi.sub_apply,hv',hs,Pi.smul_apply,smul_eq_mul]


end PeriodicAcoustic.Remark053
