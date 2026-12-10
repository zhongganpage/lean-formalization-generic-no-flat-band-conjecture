import PeriodicAcoustic.Class45CompensatedCharacterEnvelope
import PeriodicAcoustic.Class37LayeredNoFlat
import PeriodicAcoustic.UniformAxialDrift

/-! One real phase controls the physical shell compression of every
literal retained compensated character, with a valid common padding. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Classical BigOperators ContDiff

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The mixed transverse matrix in the coordinates after the marked shear. -/
abbrev tiltedTransverseMatrix (B F : UnitAddCircle → ℝ) (c : ℝ) :=
  layeredTransverseMatrix (fun z => B z+c^2*F z) (fun z => c*F z) F

theorem tiltedTransverseMatrix_continuous (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hB : Continuous B) (hF : Continuous F) :
    ∀ i j, Continuous (fun y => tiltedTransverseMatrix B F c y i j) :=
  layeredTransverseMatrix_continuous _ _ _ (hB.add (continuous_const.mul hF))
    (continuous_const.mul hF) hF

theorem tiltedTransverseMatrix_positive (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hB : ∀ z, 0 < B z) (hF : ∀ z, 0 < F z) :
    ∀ y (v : TransversePhase), v ≠ 0 → 0 < ∑ i, ∑ j, tiltedTransverseMatrix B F c y i j*(v i*v j) := by
  apply layeredTransverseMatrix_positive _ _ _ hF
  intro z
  have he : B z+c^2*F z-(c*F z)^2/F z = B z := by
    field_simp [(hF z).ne']
    ring
  simpa only [layeredPerpendicularConductivity,he] using hB z

theorem stationaryPadding_elliptic_of_one (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    {p a : ℝ} (hp : 1 ≤ p) (hOne : RealElliptic (stationaryField (fun _ => 1) G 0) a) :
    RealElliptic (stationaryField (fun _ => p) G 0) a := by
  intro x u
  have hQuad : (∑ i, ∑ j, stationaryField (fun _ => p) G 0 x i j*(u i*u j)) =
      (∑ i, ∑ j, stationaryField (fun _ => 1) G 0 x i j*(u i*u j))+(p-1)*(u 0)^2 := by
    simp [Fin.sum_univ_three,stationaryField]
    ring
  rw [hQuad]
  exact (hOne x u).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)))

theorem exists_tiltedPadding_elliptic_at_one (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hB : Continuous B) (hF : Continuous F) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z) :
    ∃ a > 0, RealElliptic (tiltedLayeredField (fun _ => 1) B F c) a := by
  let G := tiltedTransverseMatrix B F c
  have hc := stationaryField_continuous (fun _ => (1:ℝ)) G 0 continuous_const
    (tiltedTransverseMatrix_continuous B F c hB hF)
  exact (positiveField_iff_uniform hc).mp
    (stationaryField_positive (fun _ => 1) G 0 (fun _ => zero_lt_one)
      (tiltedTransverseMatrix_positive B F c hBpos hFpos))

private theorem diagonalTilt_eq_stationary (p : ℝ) (B F : UnitAddCircle → ℝ) :
    tiltedLayeredField (fun _ => p) B F 0 =
      stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0 := by
  have hB : (fun z => B z+(0:ℝ)^2*F z) = B := by funext z; simp
  have hJ : (fun z => (0:ℝ)*F z) = (0 : UnitAddCircle → ℝ) := by funext z; simp
  rw [tiltedLayeredField,hB,hJ]

private theorem diagonalTilt_entry_one (p : ℝ) (B F : UnitAddCircle → ℝ) (x : Cell) :
    tiltedLayeredField (fun _ => p) B F 0 x 1 1 = B (x 2) := by
  have h (j : Fin 2) : horizontalLift 0 j 1 = (if 0 = j then 1 else 0) := rfl
  simp [diagonalTilt_eq_stationary,stationaryField,layeredTransverseMatrix,transversePoint,h]

private theorem diagonalTilt_entry_two (p : ℝ) (B F : UnitAddCircle → ℝ) (x : Cell) :
    tiltedLayeredField (fun _ => p) B F 0 x 2 2 = F (x 2) := by
  have h (j : Fin 2) : horizontalLift 0 j 2 = (if 1 = j then 1 else 0) := rfl
  simp [diagonalTilt_eq_stationary,stationaryField,layeredTransverseMatrix,transversePoint,h]

set_option maxHeartbeats 1700000 in
/-- All literal compensated terms have a common small compression on
the actual mixed layered row shell, uniformly in the retained axial row. -/
theorem exists_compensatedCharacter_paddedShell_clearance
    (B F : UnitAddCircle → ℝ) (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi : ℝ} (hBmin : 0 < Bmin) (hFlo : 0 < Flo)
    (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (c : ℝ) (winding : ℕ → ℤ) (hwinding : ∀ N, |(winding N:ℝ)+c*N| ≤ 1/2)
    {a : ℝ} (ha : 0 < a) (hOne : RealElliptic (tiltedLayeredField (fun _ => 1) B F c) a)
    {L τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (R : Finset TransverseFastIndex)
    (hR : ∀ n ∈ R, n (Sum.inl 0) ≠ 0) :
    let G := tiltedTransverseMatrix B F c
    let hG := tiltedTransverseMatrix_continuous B F c (continuous_of_smooth_circle hBs) (continuous_of_smooth_circle hFs)
    let hGs := layeredTransverseMatrix_symmetric (fun z => B z+c^2*F z) (fun z => c*F z) F
    ∃ η > 0, ∃ N₀ : ℕ, ∀ (N M : ℕ) (E : ℝ), N₀ ≤ N → (M:ℝ) ≤ η*N → 0 ≤ E+L →
      ∃ (b : TransversePhase) (p : ℝ)
        (hell : RealElliptic (stationaryField (fun _ => p) G 0) a),
        0 ≤ p ∧ E+L < p*(2*Real.pi)^2 ∧
        ∀ n ∈ R, ∀ r m : ℤ,
          let Q (j : ℤ) := (paddedTransverseRowShell G hG hGs p ha hell b 0 E L j).starProjection
          ‖(Q r).comp ((characterL2Mul (compensatedTransverseIndex N M (winding N) n)).comp (Q m))‖ ≤ τ := by
  dsimp only
  let G := tiltedTransverseMatrix B F c
  let G₀ := layeredTransverseMatrix B 0 F
  have hcB := continuous_of_smooth_circle hBs
  have hcF := continuous_of_smooth_circle hFs
  have hBpos (z : UnitAddCircle) := hBmin.trans_le (hBbounds z).1
  have hFpos (z : UnitAddCircle) := hFlo.trans_le (hFbounds z).1
  have hGc := tiltedTransverseMatrix_continuous B F c hcB hcF
  have hGsym := layeredTransverseMatrix_symmetric (fun z => B z+c^2*F z) (fun z => c*F z) F
  have hG₀c := layeredTransverseMatrix_continuous B 0 F hcB continuous_const hcF
  have hG₀s := layeredTransverseMatrix_symmetric B 0 F
  have hG₀p := tiltedTransverseMatrix_positive B F 0 hBpos hFpos
  have hG₀pos (y : TransverseCell) (v : TransversePhase) (hv : v ≠ 0) :
      0 < ∑ i, ∑ j, G₀ y i j*(v i*v j) := by
    classical
    have hD : tiltedTransverseMatrix B F 0 = G₀ := by
      have hB : (fun z => B z+(0:ℝ)^2*F z) = B := by funext z; simp
      have hJ : (fun z => (0:ℝ)*F z) = (0 : UnitAddCircle → ℝ) := by funext z; simp
      dsimp only [tiltedTransverseMatrix,G₀]
      rw [hB,hJ]
    simpa only [hD] using hG₀p y v hv
  have hG₀nonneg (y : TransverseCell) (v : TransversePhase) :
      0 ≤ ∑ i, ∑ j, G₀ y i j*(v i*v j) := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hG₀pos y v hv).le
  obtain ⟨a₀,ha₀,hOne₀⟩ := (positiveField_iff_uniform
    (stationaryField_continuous (fun _ => (1:ℝ)) G₀ 0 continuous_const hG₀c)).mp
      (stationaryField_positive (fun _ => 1) G₀ 0 (fun _ => zero_lt_one) hG₀pos)
  have hFhi : 0 < Fhi := hFlo.trans_le ((hFbounds 0).1.trans (hFbounds 0).2)
  obtain ⟨H,hH,Q,hQ,hCaps⟩ := exists_compensatedCharacterEnvelope_uniform_caps B hBs hBpos c R
  obtain ⟨W,hW,hMomentum⟩ := eventually_compensatedCharacter_firstMomentum_bounds R hR
  obtain ⟨D,hD,hTolerance⟩ := exists_twoFastHopToleranceRadius hL hH hFhi.le hQ ha₀ Real.pi_pos hτ
  obtain ⟨η,hη,N₀,hPhase⟩ := exists_twoFastPhysical_eventually_goodShellPhase B F hcB hcF hBs hFs
    hFlo hFbounds hBmin hBbounds hL hW.le Real.pi_pos hD.le hG₀c hG₀s hG₀nonneg R
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hMomentum
  refine ⟨η,hη,max N₁ ⌈N₀⌉₊,?_⟩
  intro N M E hN hM hEL
  let k := winding N
  let w (n : TransverseFastIndex) := 2*Real.pi*(compensatedCharacterIndex N M k n 1:ℝ)
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNN₀ : N₀ ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N₁ ⌈N₀⌉₊).trans hN)
  obtain ⟨z,_,hSep⟩ := hPhase N M E c hNN₀ hM w (fun n hn => hN₁ N hNN₁ n hn M k)
  let b : TransversePhase := ![z.1,z.2]
  let p := 1+(E+L)/(2*Real.pi)^2
  have hP1 : 1 ≤ p := le_add_of_nonneg_right (div_nonneg hEL (sq_nonneg _))
  have hP0 : 0 ≤ p := zero_le_one.trans hP1
  have hπ : 0 < (2*Real.pi)^2 := by positivity
  have hPad : E+L < p*(2*Real.pi)^2 := by
    dsimp only [p]
    rw [add_mul,one_mul,div_mul_cancel₀ _ hπ.ne']
    linarith only [hπ]
  have hell : RealElliptic (stationaryField (fun _ => p) G 0) a :=
    stationaryPadding_elliptic_of_one G hP1 hOne
  have hell₀ : RealElliptic (stationaryField (fun _ => p) G₀ 0) a₀ :=
    stationaryPadding_elliptic_of_one G₀ hP1 hOne₀
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => p) G 0 continuous_const hGc)
  let hAs := stationaryField_symmetric (fun _ => p) G 0 hGsym
  let hA₀ : BoundedField (tiltedLayeredField (fun _ => p) B F 0) :=
    (diagonalTilt_eq_stationary p B F).symm ▸
      continuous_boundedField (stationaryField_continuous (fun _ => p) G₀ 0 continuous_const hG₀c)
  have hFop : ‖fieldEntryCLM (tiltedLayeredField (fun _ => p) B F 0) hA₀ 2 2‖ ≤ Fhi := by
    apply fieldEntryCLM_norm_le_of_ae_bound _ _ _ _ hFhi.le
    exact Eventually.of_forall fun x => by
      rw [diagonalTilt_entry_two,abs_of_pos (hFpos (x 2))]
      exact (hFbounds (x 2)).2
  refine ⟨b,p,hell,hP0,hPad,?_⟩
  intro n hn r m
  let u := compensatedCharacterIndex N M k n 1
  let v := k*n (Sum.inl 0)
  let j := remainingVerticalLabel M n
  let h := compensatedVerticalRatio B j
  let e := verticalWindingHarmonic j
  let K := linkedPhase b 0 0
  let d := (M:ℝ)+1
  let ρ := 2*Real.pi*D*(d*Real.sqrt (E+L+1)+d^2)
  have hρ : 0 < ρ := by dsimp only [ρ,d]; positivity
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hFrac (x : Cell) : (tiltedLayeredField (fun _ => p) B F 0 x 1 1 : ℂ)*h x = e x := by
    rw [diagonalTilt_entry_one]
    dsimp only [h,e,compensatedVerticalRatio]
    field_simp [(Complex.ofReal_ne_zero.mpr (hBpos (x 2)).ne')]
  have hStationary (i : Fin 3) (hi : i ≠ 2) (x : Cell) (t : ℝ) : h (x+coordinateShift i t) = h x := by
    have hx : (x+coordinateShift i t) 2 = x 2 := by simp [coordinateShift,Pi.single_eq_of_ne hi.symm]
    simp only [h,compensatedVerticalRatio,verticalWindingHarmonic,hx]
  have hInv (x y : Cell) (hxy : x 2 = y 2) : e x = e y := congrArg (fun z => fourier j z) hxy
  obtain ⟨hHn,hCap⟩ := hCaps n hn N M k (hwinding N)
  have hK : K 1 = z.1 := by change z.1-(0:ℝ)*0 = z.1; ring
  have hkSep (m' : ℤ) := hSep p hP0 hPad ha ha₀ hell hell₀ hA hAs n hn m'
  have hSmall := tiltedLayered_shell_compensatedHop_opNorm_le_of_derivativeCap p B F c hA hA₀ ha ha₀
    hell ((diagonalTilt_eq_stationary p B F).symm ▸ hell₀) hAs h e
    (compensatedVerticalRatio_smooth B hBs hBpos j) (verticalWindingHarmonic_smooth j)
    hFrac hStationary hInv K u v E hL hEL hρ hHn hCap hFop (hTolerance d E hd hEL)
    (fun m' => by simpa only [w,u,hK,add_comm z.1] using hkSep m')
  have hEq (r' : ℤ) : shiftedTransversePhase b 0 r' = b := by
    funext i
    simp [shiftedTransversePhase]
  change ‖(paddedTransverseRowShell G hGc hGsym p ha hell b 0 E L r).starProjection.comp
    ((characterL2Mul (compensatedTransverseIndex N M k n)).comp
      (paddedTransverseRowShell G hGc hGsym p ha hell b 0 E L m).starProjection)‖ ≤ τ
  unfold paddedTransverseRowShell
  rw [hEq r,hEq m,characterL2Mul_compensatedTransverseIndex_factor]
  simpa only [realFibreSpectralShellProjection,tiltedLayeredField,G,K,e,j,u,v,
    ContinuousLinearMap.comp_assoc] using hSmall

end PeriodicAcoustic.Class45
