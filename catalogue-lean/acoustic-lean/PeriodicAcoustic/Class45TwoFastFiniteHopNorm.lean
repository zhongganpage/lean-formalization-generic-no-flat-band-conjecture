import PeriodicAcoustic.Class45TwoFastHopTolerance

/-! The full finite correction is small on one real phase of the mixed
physical shell, with the tolerance chosen before either fast threshold. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff BigOperators

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem diagonalTilt_eq_stationary (p : ℝ) (B F : UnitAddCircle → ℝ) :
    tiltedLayeredField (fun _ => p) B F 0 =
      stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0 := by
  have hB : (fun z => B z+(0:ℝ)^2*F z) = B := by funext z; simp
  have hJ : (fun z => (0:ℝ)*F z) = (0 : UnitAddCircle → ℝ) := by funext z; simp
  rw [tiltedLayeredField,hB,hJ]

set_option maxHeartbeats 1700000 in
/-- Physical shell-compressed norm of a finite family of compensated
hops. Amplitudes are included in the scalar envelopes. -/
theorem exists_twoFastPhysical_eventually_smallFiniteHopNorm
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L W wmin a₀ H Q Fmax τ : ℝ}
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hwmin : 0 < wmin) (ha₀ : 0 < a₀)
    (hHmax : 0 ≤ H) (hQmax : 0 ≤ Q) (hFmax : 0 ≤ Fmax) (hτ : 0 < τ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {ι : Type} (I : Finset ι) :
    ∃ η > 0, ∃ N₀ : ℝ, ∀ (N M : ℕ) (E c : ℝ), N₀ ≤ (N:ℝ) → (M:ℝ) ≤ η*N → 0 ≤ E+L →
      ∀ r s : ι → ℤ, (∀ i ∈ I, wmin*N ≤ |2*Real.pi*(r i:ℝ)| ∧ |2*Real.pi*(r i:ℝ)| ≤ W*N) →
        ∃ z ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi),
          ∀ (p : ℝ), 0 ≤ p → E+L < p*(2*Real.pi)^2 →
          ∀ {a : ℝ} (ha : 0 < a)
            (hell : RealElliptic (tiltedLayeredField (fun _ => p) B F c) a)
            (_hell₀ : RealElliptic (tiltedLayeredField (fun _ => p) B F 0) a₀)
            (hA : BoundedField (tiltedLayeredField (fun _ => p) B F c))
            (hA₀ : BoundedField (tiltedLayeredField (fun _ => p) B F 0))
            (hAs : ∀ x i j, tiltedLayeredField (fun _ => p) B F c x i j =
              tiltedLayeredField (fun _ => p) B F c x j i),
            ‖fieldEntryCLM (tiltedLayeredField (fun _ => p) B F 0) hA₀ 2 2‖ ≤ Fmax →
            ∀ (h e : ι → Cell → ℂ) (_hs : ∀ i, SmoothPeriodicScalar (h i))
              (he : ∀ i, SmoothPeriodicScalar (e i)),
              (∀ i ∈ I, ∀ x, (tiltedLayeredField (fun _ => p) B F 0 x 1 1 : ℂ)*h i x = e i x) →
              (∀ i ∈ I, ∀ (j : Fin 3), j ≠ 2 → ∀ x t, h i (x+coordinateShift j t) = h i x) →
              (∀ i ∈ I, ∀ x y : Cell, x 2 = y 2 → e i x = e i y) →
              (∀ i ∈ I, ∀ x, ‖h i x‖ ≤ H) →
              (∀ i ∈ I, ∀ x, ‖scalarMomentum 2 (h i) x‖ +
                |c*(2*Real.pi*(r i:ℝ))+2*Real.pi*s i| * H ≤ Q*((M:ℝ)+1)) →
              let k := linkedPhase ![z.1,z.2] 0 0
              let P := realFibreSpectralShellProjection (tiltedLayeredField (fun _ => p) B F c)
                hA a ha hell hAs k (E-L) (E+L)
              ‖∑ i ∈ I, P.comp ((smoothL2Mul (e i) (he i)).comp
                ((characterL2Mul ![0,r i,s i]).comp P))‖ ≤ (I.card:ℝ)*τ := by
  obtain ⟨D,hD,hTolerance⟩ := exists_twoFastHopToleranceRadius hL hHmax hFmax hQmax ha₀ hwmin hτ
  obtain ⟨η,hη,N₀,hPhase⟩ := exists_twoFastPhysical_eventually_goodShellPhase B F hB hF hBs hFs
    hFlo hFbounds hBmin hBbounds hL hW hwmin hD.le hG hGsym hG₀ I
  refine ⟨η,hη,N₀,?_⟩
  intro N M E c hN hM hEL r s hrs
  let w (i : ι) := 2*Real.pi*(r i:ℝ)
  obtain ⟨z,hz,hSep⟩ := hPhase N M E c hN hM w hrs
  refine ⟨z,hz,?_⟩
  intro p hp hPad a ha hell hell₀ hA hA₀ hAs hFop h e hs he hf hStationary hInv hH hCap
  dsimp only
  let d := (M:ℝ)+1
  let ρ := 2*wmin*D*(d*Real.sqrt (E+L+1)+d^2)
  let k := linkedPhase ![z.1,z.2] 0 0
  let P := realFibreSpectralShellProjection (tiltedLayeredField (fun _ => p) B F c)
    hA a ha hell hAs k (E-L) (E+L)
  let Hop (i : ι) := P.comp ((smoothL2Mul (e i) (he i)).comp
    ((characterL2Mul ![0,r i,s i]).comp P))
  have hd : 1 ≤ d := by dsimp only [d]; exact le_add_of_nonneg_left (Nat.cast_nonneg M)
  have hρ : 0 < ρ := by
    have hd' : 0 < d := zero_lt_one.trans_le hd
    dsimp only [ρ]
    positivity
  have hellStationary : RealElliptic
      (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀ :=
    diagonalTilt_eq_stationary p B F ▸ hell₀
  have hk : k 1 = z.1 := by
    change z.1-(0:ℝ)*0 = z.1
    ring
  change ‖∑ i ∈ I, Hop i‖ ≤ (I.card:ℝ)*τ
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, τ := by
      apply Finset.sum_le_sum
      intro i hi
      apply tiltedLayered_shell_compensatedHop_opNorm_le_of_derivativeCap p B F c hA hA₀ ha ha₀
        hell hell₀ hAs (h i) (e i) (hs i) (he i) (hf i hi) (hStationary i hi) (hInv i hi)
        k (r i) (s i) E hL hEL hρ (hH i hi) (hCap i hi) hFop (hTolerance d E hd hEL)
      intro m
      have h := hSep p hp hPad ha ha₀ hell hellStationary hA hAs i hi m
      simpa only [w,hk,add_comm z.1] using h
    _ = _ := by simp

end PeriodicAcoustic.Class45
