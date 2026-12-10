import PeriodicAcoustic.Class37TransverseDensity
import PeriodicAcoustic.PeriodicShearProfile

/-! A single periodic product chart carries out the layered gauge and
optical normalization. It preserves the quasimomentum marking. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff Matrix Interval

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

private theorem circleProfile_periodic (f : UnitAddCircle → ℝ) :
    Function.Periodic (fun t : ℝ => f (t : UnitAddCircle)) 1 := by
  intro t
  change f ((t+1 : ℝ) : UnitAddCircle) = f (t : UnitAddCircle)
  have hOne : ((1 : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1,by norm_num⟩
  rw [AddCircle.coe_add,hOne,add_zero]

/-- The three real entries of a layered transverse conductivity. -/
def layeredTransverseMatrix (B J F : UnitAddCircle → ℝ) (y : TransverseCell) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B (y 1),J (y 1); J (y 1),F (y 1)]

/-- The scalar coefficient remaining after the mixed derivative is completed to a square. -/
def layeredPerpendicularConductivity (B J F : UnitAddCircle → ℝ) (z : UnitAddCircle) : ℝ :=
  B z - (J z)^2/F z

/-- The constant mean that shifts the optical second phase by the first channel momentum. -/
def layeredMeanSlope (J F : UnitAddCircle → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, J (t : UnitAddCircle)/F (t : UnitAddCircle)

/-- The positive constant coefficient of the optical second derivative. -/
def layeredOpticalStrength (F : UnitAddCircle → ℝ) : ℝ :=
  1/(opticalLength (fun t : ℝ => F (t : UnitAddCircle)) (fun _ => 1))^2

/-- The optical transverse tensor comprises a channel potential
coefficient and a constant directional square. -/
def layeredOpticalMatrix (a : UnitAddCircle → ℝ) (m σ : ℝ) (y : TransverseCell) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![a (y 1)+σ*m^2, σ*m; σ*m, σ]

private def triangularDisplacement {u v : ℝ → ℝ}
    (hu : Function.Periodic u 1) (hv : Function.Periodic v 1) :
    Fin 2 → TransverseCell → ℝ := fun j y => ![hu.lift (y 1),hv.lift (y 1)] j

private theorem triangularDisplacement_lift {u v : ℝ → ℝ}
    (hu : Function.Periodic u 1) (hv : Function.Periodic v 1)
    (y : TransversePhase) :
    transverseDisplacementLift (triangularDisplacement hu hv) y =
      ![y 0+u (y 1),y 1+v (y 1)] := by
  funext j
  fin_cases j <;> simp [transverseDisplacementLift,triangularDisplacement,transverseTorusProjection,
    Function.Periodic.lift_coe]

private theorem triangularDisplacement_smooth {u v : ℝ → ℝ}
    (hpu : Function.Periodic u 1) (hpv : Function.Periodic v 1)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (j : Fin 2) :
    ContDiff ℝ ∞ (triangularDisplacement hpu hpv j ∘ transverseTorusProjection) := by
  fin_cases j
  · change ContDiff ℝ ∞ (fun y : TransversePhase => hpu.lift ((y 1 : ℝ) : UnitAddCircle))
    simp only [Function.Periodic.lift_coe]
    exact hu.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
  · change ContDiff ℝ ∞ (fun y : TransversePhase => hpv.lift ((y 1 : ℝ) : UnitAddCircle))
    simp only [Function.Periodic.lift_coe]
    exact hv.comp (contDiff_apply ℝ ℝ (1 : Fin 2))

private theorem triangularDisplacement_matrix {u v du dv : ℝ → ℝ}
    (hpu : Function.Periodic u 1) (hpv : Function.Periodic v 1)
    (hu : ∀ t, HasDerivAt u (du t) t) (hv : ∀ t, HasDerivAt v (dv t) t)
    (y : TransversePhase) :
    transverseDisplacementMatrix (triangularDisplacement hpu hpv) (transverseTorusProjection y) =
      !![1,du (y 1); 0,1+dv (y 1)] := by
  have h (f : ℝ → ℝ) (hf : Function.Periodic f 1) (df : ℝ → ℝ)
      (hd : ∀ t, HasDerivAt f (df t) t) :
      deriv (fun t : ℝ => hf.lift (transverseTorusProjection y 1+(t : UnitAddCircle))) 0 =
        df (y 1) := by
    have he : (fun t : ℝ => hf.lift (transverseTorusProjection y 1+(t : UnitAddCircle))) =
        fun t => f (y 1+t) := by
      funext t
      simp only [transverseTorusProjection,← AddCircle.coe_add,
        Function.Periodic.lift_coe]
    rw [he]
    exact (HasDerivAt.comp_const_add (y 1) 0 (by simpa only [add_zero] using hd (y 1))).deriv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transverseDisplacementMatrix,triangularDisplacement,h u hpu du hu,h v hpv dv hv]

private theorem transverseTorusProjection_surjective :
    Function.Surjective transverseTorusProjection := by
  intro y
  obtain ⟨x,hx⟩ := torusProjection_quotient.surjective (Fin.cases 0 y)
  exact ⟨fun j => x j.succ,funext fun j => congrFun hx j.succ⟩

private theorem layeredOptical_congruence (b j f k m σ : ℝ) (hf : f ≠ 0)
    (hσ : f*k^2 = σ) (i l : Fin 2) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![b,j;j,f]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![1,m*k-j/f;0,k]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![b-j^2/f+σ*m^2,σ*m;σ*m,σ]
    (∑ p, ∑ r, D i p*G p r*D l r) = H i l := by
  subst σ
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two] <;> field_simp <;> ring

/-- The actual layered optical chart. Its shear removes the periodic
part of the mixed derivative while retaining the exact mean slope. -/
theorem exists_layeredOpticalChart (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) :
    ∃ (η ζ : Fin 2 → TransverseCell → ℝ) (a : UnitAddCircle → ℝ),
      (∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) ∧
      (∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection)) ∧
      Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) ∧
      Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) ∧
      ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle)) ∧
      (∀ c : ℝ, (∀ z, c ≤ layeredPerpendicularConductivity B J F z) → ∀ z, c ≤ a z) ∧
      (∀ c : ℝ, (∀ z, layeredPerpendicularConductivity B J F z ≤ c) → ∀ z, a z ≤ c) ∧
      0 < layeredOpticalStrength F ∧
      (∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η (transverseTorusProjection y) i p *
        layeredTransverseMatrix B J F (transverseTorusProjection y) p r *
        transverseDisplacementMatrix η (transverseTorusProjection y) j r) =
        layeredOpticalMatrix a (layeredMeanSlope J F) (layeredOpticalStrength F)
          (transverseTorusProjection (transverseDisplacementLift η y)) i j) ∧
      (∀ x y : Cell, x 2 = y 2 →
        transverseDensityFactor ζ x = transverseDensityFactor ζ y) := by
  let f (t : ℝ) := F (t : UnitAddCircle)
  let b (t : ℝ) := B (t : UnitAddCircle)
  let j (t : ℝ) := J (t : UnitAddCircle)
  let c : ℝ → ℝ := fun _ => 1
  let k := opticalJacobian f c
  let S := axialOpticalChart f c hF contDiff_const (fun _ => hFpos _) (fun _ => zero_lt_one)
    (circleProfile_periodic F) (fun _ => rfl)
  let m := layeredMeanSlope J F
  let r (t : ℝ) := j t/f t
  have hks : ContDiff ℝ ∞ k :=
    opticalJacobian_smooth f c hF contDiff_const (fun _ => hFpos _) (fun _ => zero_lt_one)
  have hrs : ContDiff ℝ ∞ r := hJ.div hF (fun _ => (hFpos _).ne')
  have hkp : Function.Periodic k 1 := opticalJacobian_periodic f c (circleProfile_periodic F) (fun _ => rfl)
  have hrp : Function.Periodic r 1 := fun t => congrArg₂ (·/·)
    (circleProfile_periodic J t) (circleProfile_periodic F t)
  have hMean : (∫ t in (0:ℝ)..1, m*k t-r t) = 0 := by
    have hm : (∫ t in (0:ℝ)..1, k t) = 1 :=
      opticalJacobian_mean_one f c hF.continuous continuous_const (fun _ => hFpos _) (fun _ => zero_lt_one)
    rw [intervalIntegral.integral_sub ((hks.continuous.const_mul m).intervalIntegrable 0 1)
      (hrs.continuous.intervalIntegrable 0 1),intervalIntegral.integral_const_mul,hm,mul_one]
    exact sub_self m
  obtain ⟨u,hup,hus,hud⟩ := exists_smooth_periodic_primitive (fun t => m*k t-r t)
    ((contDiff_const.mul hks).sub hrs)
    (fun t => by change m*k (t+1)-r (t+1) = m*k t-r t; rw [hkp t,hrp t]) hMean
  let v (t : ℝ) := S.map t-t
  let U (t : ℝ) := -u (S.map.symm t)
  let V (t : ℝ) := S.map.symm t-t
  have hS1 (t : ℝ) : S.map (t+1) = S.map t+1 := by simpa only [Int.cast_one] using S.forward_add_int t 1
  have hK1 (t : ℝ) : S.map.symm (t+1) = S.map.symm t+1 := by simpa only [Int.cast_one] using S.inverse_add_int t 1
  have hvp : Function.Periodic v 1 := fun t => by dsimp only [v]; rw [hS1]; ring
  have hUp : Function.Periodic U 1 := fun t => by dsimp only [U]; rw [hK1,hup]
  have hVp : Function.Periodic V 1 := fun t => by dsimp only [V]; rw [hK1]; ring
  let η := triangularDisplacement hup hvp
  let ζ := triangularDisplacement hUp hVp
  have hη := triangularDisplacement_smooth hup hvp hus (S.forward_smooth.sub contDiff_id)
  have hζ := triangularDisplacement_smooth hUp hVp (hus.comp S.inverse_smooth).neg
    (S.inverse_smooth.sub contDiff_id)
  have hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) := by
    intro y
    rw [triangularDisplacement_lift hup hvp,triangularDisplacement_lift hUp hVp]
    funext i
    fin_cases i <;> simp [U,V,v,S.map.symm_apply_apply]
  have hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η) := by
    intro y
    rw [triangularDisplacement_lift hUp hVp,triangularDisplacement_lift hup hvp]
    funext i
    fin_cases i <;> simp [U,V,v,S.map.apply_symm_apply]
  let a₀ (t : ℝ) := layeredPerpendicularConductivity B J F (S.map.symm t : UnitAddCircle)
  have ha₀p : Function.Periodic a₀ 1 := fun t => by
    dsimp only [a₀]
    rw [hK1]
    exact circleProfile_periodic (layeredPerpendicularConductivity B J F) (S.map.symm t)
  let a := ha₀p.lift
  have ha₀s : ContDiff ℝ ∞ a₀ :=
    (hB.sub ((hJ.pow 2).div hF (fun _ => (hFpos _).ne'))).comp S.inverse_smooth
  have ha : ContDiff ℝ ∞ (fun t : ℝ => a (t : UnitAddCircle)) := by
    simpa only [a,Function.Periodic.lift_coe] using ha₀s
  have hstrength : 0 < layeredOpticalStrength F := by
    have hL := opticalLength_pos f c hF.continuous continuous_const (fun _ => hFpos _) (fun _ => zero_lt_one)
    change 0 < 1/(opticalLength f c)^2
    positivity
  have hmatrix (y : TransversePhase) :
      transverseDisplacementMatrix η (transverseTorusProjection y) =
        !![1,m*k (y 1)-r (y 1); 0,k (y 1)] := by
    have hs (t : ℝ) : HasDerivAt S.map (k t) t := S.deriv t
    rw [triangularDisplacement_matrix hup hvp hud (fun t => (hs t).sub (hasDerivAt_id t))]
    simp
  have hkinv (t : ℝ) : k (S.map.symm t) ≠ 0 :=
    (opticalJacobian_pos f c hF.continuous continuous_const (fun _ => hFpos _) (fun _ => zero_lt_one) _).ne'
  have hImatrix (y : TransversePhase) :
      transverseDisplacementMatrix ζ (transverseTorusProjection y) =
        !![1,-((m*k (S.map.symm (y 1))-r (S.map.symm (y 1)))*(k (S.map.symm (y 1)))⁻¹);
          0,(k (S.map.symm (y 1)))⁻¹] := by
    have hKi (t : ℝ) : HasDerivAt S.map.symm (k (S.map.symm t))⁻¹ t :=
      S.inverse_deriv t (hkinv t)
    rw [triangularDisplacement_matrix hUp hVp
      (fun t => ((hud (S.map.symm t)).comp t (hKi t)).neg)
      (fun t => (hKi t).sub (hasDerivAt_id t))]
    simp
  refine ⟨η,ζ,a,hη,hζ,hl,hr,ha,?_,?_,hstrength,?_,?_⟩
  · intro d hd z
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
    simpa only [a,Function.Periodic.lift_coe,a₀] using hd (S.map.symm t : UnitAddCircle)
  · intro d hd z
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
    simpa only [a,Function.Periodic.lift_coe,a₀] using hd (S.map.symm t : UnitAddCircle)
  · intro y i l
    let t := y 1
    have hf : f t ≠ 0 := (hFpos _).ne'
    have hbal : f t*(k t)^2 = layeredOpticalStrength F :=
      opticalJacobian_balance f c t (hFpos _) zero_lt_one
    have hA : a (transverseTorusProjection (transverseDisplacementLift η y) 1) =
        layeredPerpendicularConductivity B J F (t : UnitAddCircle) := by
      rw [triangularDisplacement_lift hup hvp]
      simp [a,a₀,transverseTorusProjection,v,S.map.symm_apply_apply,t]
    rw [hmatrix,layeredTransverseMatrix,layeredOpticalMatrix,hA]
    exact layeredOptical_congruence (b t) (j t) (f t) (k t) m _ hf hbal i l
  · have hkInvPer : Function.Periodic (fun t => (k (S.map.symm t))⁻¹) 1 :=
      fun t => by
        change (k (S.map.symm (t+1)))⁻¹ = (k (S.map.symm t))⁻¹
        rw [hK1,hkp (S.map.symm t)]
    have hρ (x : Cell) : transverseDensityFactor ζ x = Real.sqrt |hkInvPer.lift (x 2)| := by
      obtain ⟨s,hs⟩ := transverseTorusProjection_surjective (transversePoint x)
      have hs' : (s 1 : UnitAddCircle) = x 2 := congrFun hs 1
      rw [transverseDensityFactor,transverseProductDisplacement_jacobian,← hs,hImatrix,
        Matrix.det_fin_two,← hs',Function.Periodic.lift_coe]
      simp
    intro x y hxy
    rw [hρ,hρ,hxy]

end PeriodicAcoustic.Class37
