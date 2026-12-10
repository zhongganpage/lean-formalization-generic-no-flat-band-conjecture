import PeriodicAcoustic.Class71OpticalHorizontalPullback

/-! A separated normalized reciprocal density gives a literal formula
for the axial chart and its transverse derivative. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class71

open Class43

abbrev opticalLiftPoint (t : ℝ) (y : TransversePhase) : Phase := Fin.cases t y

@[simp] theorem opticalLiftPoint_zero (t : ℝ) (y : TransversePhase) :
    opticalLiftPoint t y 0 = t := rfl

@[simp] theorem opticalLiftPoint_succ (t : ℝ) (y : TransversePhase) (i : Fin 2) :
    opticalLiftPoint t y i.succ = y i := rfl

private theorem opticalLiftPoint_shift_axial (t s : ℝ) (y : TransversePhase) :
    opticalLiftPoint t y+s • coordinateUnit 0 = opticalLiftPoint (t+s) y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coordinateUnit]
  · simp [coordinateUnit]

private theorem opticalLiftPoint_shift_transverse (t s : ℝ) (y : TransversePhase) (j : Fin 2) :
    opticalLiftPoint t y+s • coordinateUnit j.succ =
      opticalLiftPoint t (y+s • Pi.single j 1) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [coordinateUnit]
  · by_cases hk : k = j
    · subst k
      simp [coordinateUnit]
    · simp [coordinateUnit,Pi.single_eq_of_ne hk,Pi.single_eq_of_ne (fun h => hk (Fin.succ_injective _ h))]

private theorem hasDerivAt_opticalDisplacementLift_axis
    (a : Fin 3 → Cell → ℝ) (ha : SmoothDisplacement a) (x : Phase) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ => displacementLift a (x+s • coordinateUnit j) i)
      (displacementMatrix a (torusProjection x) i j) 0 := by
  have hShift : HasDerivAt (fun s : ℝ => x+s • coordinateUnit j) (coordinateUnit j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (coordinateUnit j)).const_add x
  let L := fderiv ℝ (displacementLift a) x
  have hL : HasFDerivAt (displacementLift a) L x :=
    (ha.lift.differentiable (by simp) x).hasFDerivAt
  have hval := (hasFDerivAt_apply i (displacementLift a x)).comp x hL
  have h := hval.comp_hasDerivAt_of_eq 0 hShift (by simp)
  rw [← ha.deriv_toMatrix x,LinearMap.toMatrix'_apply]
  exact h

theorem harmonicOptical_separated_axial_lift
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (f : TransversePhase → ℝ) (φ φ' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (h0 : φ 0 = 0)
    (hDensity : ∀ t y,
      opticalHarmonicTorusValue b (torusProjection (opticalLiftPoint t y)) /
        b (torusProjection (opticalLiftPoint t y)) = 1+f y*φ' t)
    (t : ℝ) (y : TransversePhase) :
    displacementLift D.forward (opticalLiftPoint t y) 0 =
      t+f y*φ t+displacementLift D.forward (opticalLiftPoint 0 y) 0 := by
  let g (t : ℝ) := displacementLift D.forward (opticalLiftPoint t y) 0
  have hd (s : ℝ) : HasDerivAt g (1+f y*φ' s) s := by
    have h := hasDerivAt_opticalDisplacementLift_axis D.forward D.hSmoothForward (opticalLiftPoint s y) 0 0
    simp only [opticalLiftPoint_shift_axial,D.hColumn,hDensity] at h
    have hShift : HasDerivAt (fun r : ℝ => r-s) 1 s := (hasDerivAt_id s).sub_const s
    have hEq := h.comp_of_eq s hShift (sub_self s).symm
    have hFun : ((fun r : ℝ => g (s+r)) ∘ fun r => r-s) = g := by
      funext r
      change g (s+(r-s)) = g r
      rw [show s+(r-s)=r by ring]
    have hEq' : HasDerivAt ((fun r : ℝ => g (s+r)) ∘ fun r => r-s) (1+f y*φ' s) s := by
      simpa only [ite_true,mul_one] using hEq
    rwa [hFun] at hEq'
  have hh (s : ℝ) : HasDerivAt (fun r : ℝ => g r-(r+f y*φ r)) 0 s := by
    have hq : HasDerivAt (fun r : ℝ => r+f y*φ r) (1+f y*φ' s) s :=
      (hasDerivAt_id s).add ((hφ s).const_mul (f y))
    convert (hd s).sub hq using 1 <;> first | rfl | simp [sub_self]
  have h := is_const_of_deriv_eq_zero (fun s => (hh s).differentiableAt) (fun s => (hh s).deriv) t 0
  change g t-(t+f y*φ t) = g 0-(0+f y*φ 0) at h
  rw [h0,mul_zero,add_zero,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

theorem harmonicOptical_separated_transverse_entry
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b)
    (f : TransversePhase → ℝ) (φ φ' : ℝ → ℝ)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (h0 : φ 0 = 0)
    (hDensity : ∀ t y,
      opticalHarmonicTorusValue b (torusProjection (opticalLiftPoint t y)) /
        b (torusProjection (opticalLiftPoint t y)) = 1+f y*φ' t)
    (t : ℝ) (y : TransversePhase) (j : Fin 2) (v : ℝ)
    (hF : HasDerivAt (fun s : ℝ => f (y+s • Pi.single j 1)) v 0) :
    displacementMatrix D.forward (torusProjection (opticalLiftPoint t y)) 0 j.succ =
      v*φ t+displacementMatrix D.forward (torusProjection (opticalLiftPoint 0 y)) 0 j.succ := by
  have ht := hasDerivAt_opticalDisplacementLift_axis D.forward D.hSmoothForward (opticalLiftPoint t y) 0 j.succ
  have h00 := hasDerivAt_opticalDisplacementLift_axis D.forward D.hSmoothForward (opticalLiftPoint 0 y) 0 j.succ
  simp_rw [opticalLiftPoint_shift_transverse] at ht h00
  have hh := ((hasDerivAt_const (0:ℝ) t).add (hF.mul_const (φ t))).add h00
  rw [zero_add] at hh
  have hEq : (fun z : ℝ => displacementLift D.forward (opticalLiftPoint t (y+z • Pi.single j 1)) 0) =
      (fun z : ℝ => t+f (y+z • Pi.single j 1)*φ t+
        displacementLift D.forward (opticalLiftPoint 0 (y+z • Pi.single j 1)) 0) :=
    funext (fun z => harmonicOptical_separated_axial_lift D f φ φ' hφ h0 hDensity t _)
  rw [hEq] at ht
  exact ht.unique hh

end PeriodicAcoustic.Class71
