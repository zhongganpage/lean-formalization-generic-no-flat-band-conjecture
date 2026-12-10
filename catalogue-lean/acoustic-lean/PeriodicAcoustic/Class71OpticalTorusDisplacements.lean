import PeriodicAcoustic.Class71HarmonicTorusProfile

/-! The harmonic axial map is an actual smooth lift in the physical
lattice marking and its Jacobian is the normalized axial density. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class71

open Class69

private def opticalCycle {A : Type*} (x : Fin 3 → A) : Fin 3 → A := ![x 1,x 2,x 0]

private def opticalUncycle {A : Type*} (x : Fin 3 → A) : Fin 3 → A := ![x 2,x 0,x 1]

private theorem opticalUncycle_cycle {A : Type*} (x : Fin 3 → A) : opticalUncycle (opticalCycle x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem opticalCycle_uncycle {A : Type*} (x : Fin 3 → A) : opticalCycle (opticalUncycle x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem opticalCycle_contDiff : ContDiff ℝ ∞ (opticalCycle : Phase → Phase) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply ℝ ℝ 1
  · exact contDiff_apply ℝ ℝ 2
  · exact contDiff_apply ℝ ℝ 0

private theorem opticalCycle_projection (p : Phase) :
    opticalCycle (torusProjection p) = torusProjection (opticalCycle p) := by
  funext i
  fin_cases i <;> rfl

private theorem opticalUncycle_projection (p : Phase) :
    opticalUncycle (torusProjection p) = torusProjection (opticalUncycle p) := by
  funext i
  fin_cases i <;> rfl

private def opticalPhysicalDisplacement (a : Fin 3 → Cell → ℝ) (i : Fin 3) (x : Cell) : ℝ :=
  opticalUncycle (fun j => a j (opticalCycle x)) i

private theorem opticalPhysicalDisplacement_smooth (a : Fin 3 → Cell → ℝ)
    (ha : SmoothDisplacement a) : SmoothDisplacement (opticalPhysicalDisplacement a) := by
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun p => a 2 (opticalCycle (torusProjection p)))
    simpa only [opticalCycle_projection,Function.comp_def] using (ha 2).comp opticalCycle_contDiff
  · change ContDiff ℝ ∞ (fun p => a 0 (opticalCycle (torusProjection p)))
    simpa only [opticalCycle_projection,Function.comp_def] using (ha 0).comp opticalCycle_contDiff
  · change ContDiff ℝ ∞ (fun p => a 1 (opticalCycle (torusProjection p)))
    simpa only [opticalCycle_projection,Function.comp_def] using (ha 1).comp opticalCycle_contDiff

private theorem opticalPhysicalDisplacement_lift (a : Fin 3 → Cell → ℝ) (p : Phase) :
    displacementLift (opticalPhysicalDisplacement a) p =
      opticalUncycle (displacementLift a (opticalCycle p)) := by
  have hP := opticalCycle_projection p
  funext i
  simp only [displacementLift,opticalPhysicalDisplacement,hP]
  fin_cases i <;> rfl

private theorem opticalProjection_shift (p : Phase) (t : ℝ) :
    torusProjection ![p 0+t,p 1,p 2] = torusProjection p + coordinateShift 0 t := by
  funext i
  fin_cases i
  · exact (AddCircle.coe_add ..).trans (by simp [coordinateShift,torusProjection])
  · simp [torusProjection,coordinateShift]
  · simp [torusProjection,coordinateShift]

private theorem opticalDisplacement_axialColumn (a : Fin 3 → Cell → ℝ) (ha : SmoothDisplacement a)
    (j : Cell → ℝ)
    (hShift : ∀ (p : Phase), HasDerivAt
      (fun t : ℝ => displacementLift a ![p 0+t,p 1,p 2] 0) (j (torusProjection p)) 0)
    (h1 : ∀ x, a 1 x = 0) (h2 : ∀ x, a 2 x = 0) (x : Cell) (i : Fin 3) :
    displacementMatrix a x i 0 = if i = 0 then j x else 0 := by
  obtain ⟨p,rfl⟩ := torusProjection_quotient.surjective x
  fin_cases i
  · have hs := (ha.complex_coord 0).hasDerivAt_translate (torusProjection p) 0 0
    rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal _ (ha.complex_coord 0)] at hs
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hs
    have hd : HasDerivAt (fun t : ℝ => a 0 (torusProjection p + coordinateShift 0 t))
        (realCoordinateDeriv 0 (a 0) (torusProjection p)) 0 := by
      simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using hr
    have hx : HasDerivAt (fun t : ℝ => p 0+t) 1 0 := (hasDerivAt_id 0).const_add (p 0)
    have hEq : (fun t : ℝ => displacementLift a ![p 0+t,p 1,p 2] 0) =
        (fun t : ℝ => p 0+t+a 0 (torusProjection p+coordinateShift 0 t)) := by
      funext t
      change p 0+t+a 0 (torusProjection ![p 0+t,p 1,p 2]) = _
      rw [opticalProjection_shift]
    have hS := hShift p
    rw [hEq] at hS
    change 1 + realCoordinateDeriv 0 (a 0) (torusProjection p) = j (torusProjection p)
    exact (hx.add hd).unique hS
  · simp [displacementMatrix,show a 1 = fun _ => 0 from funext h1,realCoordinateDeriv]
  · simp [displacementMatrix,show a 2 = fun _ => 0 from funext h2,realCoordinateDeriv]

/-- The literal chart changes the axial coordinate and fixes the two
marked transverse coordinates. -/
theorem exists_harmonicAxialDisplacements (b : Cell → ℝ)
    (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hp : ∀ x, 0 < b x) :
    ∃ a a' : Fin 3 → Cell → ℝ, SmoothDisplacement a ∧ SmoothDisplacement a' ∧
      Function.LeftInverse (displacementLift a') (displacementLift a) ∧
      Function.RightInverse (displacementLift a') (displacementLift a) ∧
      (∀ y : Phase, displacementLift a y =
        ![∫ t in 0..y 0, opticalNormalizedDensity (opticalAxialLastCoefficient b) (y 1) (y 2) t,y 1,y 2]) ∧
      (∀ x i, displacementMatrix a x i 0 = if i = 0 then opticalHarmonicTorusValue b x/b x else 0) ∧
      (∀ x (i : Fin 2) k, displacementMatrix a x i.succ k = if i.succ = k then 1 else 0) ∧
      (∀ x, displacementJacobian a x = opticalHarmonicTorusValue b x/b x) := by
  let B := opticalAxialLastCoefficient b
  have hBs := opticalAxialLastCoefficient_contDiff b hb
  have hBp (y z t : ℝ) : 0 < B y z t := hp _
  have hP1 (z t : ℝ) : Function.Periodic (fun y => B y z t) 1 := cellLiftDensity_periodic_horizontal b t z
  have hP2 (y t : ℝ) : Function.Periodic (fun z => B y z t) 1 := cellLiftDensity_periodic_vertical b t y
  have hPt (y z : ℝ) : Function.Periodic (B y z) 1 := cellLiftDensity_periodic_time b y z
  let T := movingAxialOpticalMassChart B hBs hBp hP1 hP2 hPt
  let j (x : Cell) := opticalHarmonicTorusValue b x/b x
  have hj (p : Phase) : j (torusProjection p) = opticalNormalizedDensity B (p 1) (p 2) (p 0) := by
    unfold j
    rw [opticalHarmonicTorus_lift]
    congr 1
    apply congrArg b
    funext i
    fin_cases i <;> rfl
  have hjp (x : Cell) : 0 < j x := div_pos (opticalHarmonicTorus_pos b hb hp x) (hp x)
  have hDesc (p : Phase) : j (opticalUncycle (torusProjection p)) =
      opticalNormalizedDensity B (p 0) (p 1) (p 2) := by
    rw [opticalUncycle_projection]
    exact hj (opticalUncycle p)
  obtain ⟨D⟩ := T.exists_massChartDisplacements (j ∘ opticalUncycle) hDesc
    (opticalNormalizedDensity_contDiff B hBs hBp) (fun y z t => by
      have hEq : j (torusProjection ![t,y,z]) = opticalNormalizedDensity B y z t := hj ![t,y,z]
      rw [← hEq]
      exact hjp _)
    (fun y z t n => by simpa only [mul_one] using ((opticalNormalizedDensity_periodicFirst B hP1 z t).int_mul n) y)
    (fun y z t n => by simpa only [mul_one] using ((opticalNormalizedDensity_periodicSecond B hP2 y t).int_mul n) z)
  let a := opticalPhysicalDisplacement D.forward
  let a' := opticalPhysicalDisplacement D.inverse
  have ha := opticalPhysicalDisplacement_smooth _ D.smooth_forward
  have ha' := opticalPhysicalDisplacement_smooth _ D.smooth_inverse
  have hl : Function.LeftInverse (displacementLift a') (displacementLift a) := by
    intro p
    simp only [a,a',opticalPhysicalDisplacement_lift,opticalCycle_uncycle]
    rw [D.left (opticalCycle p),opticalUncycle_cycle]
  have hr : Function.RightInverse (displacementLift a') (displacementLift a) := by
    intro p
    simp only [a,a',opticalPhysicalDisplacement_lift,opticalCycle_uncycle]
    rw [D.right (opticalCycle p),opticalUncycle_cycle]
  have hBc (y z : ℝ) : Continuous (B y z) :=
    hBs.continuous.comp ((continuous_const : Continuous (fun _ : ℝ => (y,z))).prodMk continuous_id)
  have hCoords (p : Phase) : displacementLift a p =
      ![(T.equiv (p 1,p 2,p 0)).2.2,p 1,p 2] := by
    change displacementLift (opticalPhysicalDisplacement D.forward) p = _
    rw [opticalPhysicalDisplacement_lift,D.forward_eq]
    rw [show T.coordinateMap (opticalCycle p) =
      ![(T.equiv (p 1,p 2,p 0)).1,(T.equiv (p 1,p 2,p 0)).2.1,(T.equiv (p 1,p 2,p 0)).2.2] from rfl]
    rw [movingAxialOpticalChart_coordinates B hBc hBp T]
    rfl
  have hShift (p : Phase) : HasDerivAt (fun t : ℝ => displacementLift a ![p 0+t,p 1,p 2] 0)
      (j (torusProjection p)) 0 := by
    simp only [hCoords,Matrix.cons_val_zero,hj]
    change HasDerivAt (fun t : ℝ => (T.equiv (p 1,p 2,p 0+t)).2.2)
      (opticalNormalizedDensity B (p 1) (p 2) (p 0)) 0
    have h := movingAxialOpticalChart_axial_derivative B hBc hBp T (p 1) (p 2) (p 0)
    have ht : HasDerivAt (fun t : ℝ => p 0+t) 1 0 := (hasDerivAt_id 0).const_add (p 0)
    have he : p 0 + (0:ℝ) = p 0 := add_zero _
    rw [← he] at h
    simpa only [Function.comp_def,mul_one,he] using h.comp 0 ht
  have hZero (i : Fin 3) (hi : i ≠ 0) (x : Cell) : a i x = 0 := by
    obtain ⟨p,rfl⟩ := torusProjection_quotient.surjective x
    have h := congrArg (fun y : Phase => y i) (hCoords p)
    fin_cases i
    · exact (hi rfl).elim
    · change p 1 + a 1 (torusProjection p) = p 1 at h
      change a 1 (torusProjection p) = 0
      exact add_left_cancel (h.trans (add_zero _).symm)
    · change p 2 + a 2 (torusProjection p) = p 2 at h
      change a 2 (torusProjection p) = 0
      exact add_left_cancel (h.trans (add_zero _).symm)
  have hCol := opticalDisplacement_axialColumn a ha j hShift (hZero 1 (by decide)) (hZero 2 (by decide))
  have hRow (x : Cell) (i : Fin 3) (hi : i ≠ 0) (k : Fin 3) :
      displacementMatrix a x i k = if i = k then 1 else 0 := by
    unfold displacementMatrix
    rw [show a i = fun _ => 0 from funext (hZero i hi)]
    simp [realCoordinateDeriv]
  refine ⟨a,a',ha,ha',hl,hr,fun p => ?_,hCol,fun x i k => hRow x i.succ (Fin.succ_ne_zero i) k,
    fun x => ?_⟩
  · rw [hCoords,movingAxialOpticalChart_coordinates B hBc hBp T]
  · change |(Matrix.of (displacementMatrix a x)).det| = j x
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply,hRow x 1 (by decide),hRow x 2 (by decide),hCol]
    simp [show (2:Fin 3) ≠ 1 by decide,show (2:Fin 3) ≠ 0 by decide,abs_of_pos (hjp x)]

end PeriodicAcoustic.Class71

