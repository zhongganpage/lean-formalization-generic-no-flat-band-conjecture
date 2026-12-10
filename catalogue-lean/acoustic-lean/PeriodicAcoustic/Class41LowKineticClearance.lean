import PeriodicAcoustic.Class41LayeredChannelOptical
import PeriodicAcoustic.Class41LayeredShiftClearance

/-! A channel whose first transverse kinetic energy is already above
the shell cannot supply a dangerous source. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The physical padded projection vanishes in a first transverse
channel whose ellipticity floor exceeds the top of the shell. -/
theorem paddedLayeredChannel_eq_zero_of_kinetic_floor
    (B F : UnitAddCircle → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b : TransversePhase) {E L : ℝ} (hpad : E+L < p*(2*Real.pi)^2) (m : ℤ)
    (hkin : E+L < a₀*(b 0+2*Real.pi*(m:ℝ))^2) :
    (firstChannelL2Projection m).comp (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
      hG hGsym p ha₀ hell b 0 E L 0).starProjection = 0 := by
  ext x : 1
  let G := layeredTransverseMatrix B 0 F
  let A := stationaryField (fun _ => p) G 0
  let W := paddedTransverseRowShell G hG hGsym p ha₀ hell b 0 E L 0
  let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
  change firstChannelL2Projection m (W.starProjection x) = 0
  by_contra hNZ
  obtain ⟨ℓ,hℓ,u,hu,_,hchan,hEq⟩ :=
    exists_layeredPhysicalChannel_eigenstate_of_shell B F p hG hGsym hG₀ hp ha₀ hell b hpad m
      (W.starProjection_apply_mem x) hNZ
  let hAu := continuous_boundedField (stationaryField_continuous (fun _ => p) G 0 continuous_const hG)
  have hk : k 1 = b 0 := by
    change shiftedTransversePhase b 0 0 0 - (0 : TransversePhase) 0 * 0 = _
    simp [shiftedTransversePhase]
  have hgrad : u.grad 1 = ((2*Real.pi*(m:ℝ)+b 0 : ℝ) : ℂ) • u.val := by
    have hg := firstChannelFormProjection_first_grad m u
    have hfix : firstChannelL2Projection m (u.grad 1) = u.grad 1 :=
      (firstChannelL2Projection_eq_self_iff _ _).mpr fun n hn => by
        rw [u.grad_coeff, (firstChannelL2Projection_eq_self_iff _ _).mp hchan n hn, mul_zero]
    simp only [firstChannelFormProjection_grad, hfix, firstChannelFormProjection_value, hchan] at hg
    change u.grad 1 = ((2*Real.pi*(m:ℝ)+k 1 : ℝ) : ℂ) • u.val at hg
    rwa [hk] at hg
  have hfloor := weakForm_floor hAu hell u
  have hnorm : (inner ℂ u.val u.val).re = ‖u.val‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [kinetic, (gradient_parseval k u.val u.grad u.grad_coeff).tsum_eq, hEq u,
    Complex.re_ofReal_mul, hnorm] at hfloor
  simp_rw [← mass_fourierCoeff, mass_eq_norm] at hfloor
  have hgradle : ‖u.grad 1‖^2 ≤ ∑ i : Fin 3, ‖u.grad i‖^2 :=
    Finset.single_le_sum (f := fun i => ‖u.grad i‖^2) (fun i _ => sq_nonneg _) (Finset.mem_univ 1)
  have huineq := (mul_le_mul_of_nonneg_left hgradle ha₀.le).trans hfloor
  rw [hgrad, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, add_comm (2*Real.pi*(m:ℝ)) (b 0)] at huineq
  have hNormPos : 0 < ‖u.val‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  have hℓlow : a₀*(b 0+2*Real.pi*(m:ℝ))^2 ≤ ℓ :=
    (le_of_mul_le_mul_right (by simpa only [mul_assoc] using huineq) hNormPos)
  linarith only [hℓlow, (abs_le.mp hℓ).2, hkin]

/-- For a sufficiently large winding, every dangerous source channel
lies above the physical shell throughout an explicit positive
quadratic energy window. -/
theorem eventually_layeredWinding_no_dangerousChannel_of_low_energy
    (B F : UnitAddCircle → ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀) {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ E ≥ (0:ℝ), E ≤ (a₀*(Real.pi/4)^2/2)*(N:ℝ)^2 →
      ∀ (b : TransversePhase) (p : ℝ) (_ : 0 ≤ p)
        (hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀),
        E+L < p*(2*Real.pi)^2 →
          ∀ n ∈ R, ∀ m : ℤ,
            |b 0+2*Real.pi*(m:ℝ)+2*Real.pi*(windingCharacterIndex N n 1:ℝ)/2| ≤
              D*Real.sqrt (E+L+1)/N →
                (firstChannelL2Projection m).comp (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
                  hG hGsym p ha₀ hell b 0 E L 0).starProjection = 0 := by
  let C := a₀*(Real.pi/4)^2/2
  have hC : 0 < C := by dsimp only [C]; positivity
  let K := D*Real.sqrt (C+L+1)
  let T := max (1:ℝ) (max (4*K/Real.pi) (L/C+1))
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt T
  obtain ⟨A,hA,hW⟩ := eventually_linear_windingCharacterIndex_bounds R hR
  filter_upwards [eventually_ge_atTop N₀, hW] with N hN hwind
  intro E hE hEC b p hp hell hpad n hn m hDanger
  let q := b 0+2*Real.pi*(m:ℝ)
  let w := 2*Real.pi*(windingCharacterIndex N n 1:ℝ)
  have hNReal : T < (N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hN1 : 1 ≤ (N:ℝ) := (le_max_left _ _).trans hNReal.le
  have hNpos : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
  have hN2 : (N:ℝ) ≤ (N:ℝ)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right hNpos.le hN1
  have hN2' : 1 ≤ (N:ℝ)^2 := hN1.trans hN2
  have hK : K ≤ Real.pi*(N:ℝ)/4 := by
    have hh : 4*K/Real.pi ≤ (N:ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hNReal.le)
    have hh' := (div_le_iff₀ Real.pi_pos).mp hh
    linarith
  have hLK : L < C*(N:ℝ)^2 := by
    have hh : L/C+1 < (N:ℝ) :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hNReal)
    have h₁ : L/C < (N:ℝ) := by linarith
    exact ((div_lt_iff₀ hC).mp h₁).trans_le
      (by rw [mul_comm _ C]; exact mul_le_mul_of_nonneg_left hN2 hC.le)
  have hwidth : D*Real.sqrt (E+L+1)/N ≤ K := by
    apply (div_le_iff₀ hNpos).mpr
    have hEL : E+L+1 ≤ (C+L+1)*(N:ℝ)^2 := by
      have hh := mul_le_mul_of_nonneg_left hN2' (show 0 ≤ L+1 by linarith)
      change E ≤ C*(N:ℝ)^2 at hEC
      nlinarith only [hh, hEC]
    have hroot := Real.sqrt_le_sqrt hEL
    rw [Real.sqrt_mul (by linarith : 0 ≤ C+L+1), Real.sqrt_sq hNpos.le] at hroot
    simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_left hroot hD
  have hwlow : Real.pi*(N:ℝ) ≤ |w| := by
    rw [show w = 2*Real.pi*(windingCharacterIndex N n 1:ℝ) from rfl,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    have hh := mul_le_mul_of_nonneg_left (hwind n hn).1 (show 0 ≤ 2*Real.pi by positivity)
    linarith only [hh]
  have hqAbs : Real.pi*(N:ℝ)/4 ≤ |q| := by
    have htri : |w|/2 ≤ |q+w/2|+|q| := by
      calc
        _ = |w/2| := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        _ = |q+w/2-q| := congrArg abs (by ring)
        _ ≤ _ := abs_sub (q+w/2) q
    have hsmall : |q+w/2| ≤ Real.pi*(N:ℝ)/4 := (hDanger.trans hwidth).trans hK
    linarith only [htri, hwlow, hsmall]
  have hbound : a₀*(Real.pi/4)^2*(N:ℝ)^2 ≤ a₀*q^2 := by
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ Real.pi*(N:ℝ)/4) (abs_nonneg q)).mpr hqAbs
    rw [sq_abs] at hh
    calc
      _ = a₀*(Real.pi*(N:ℝ)/4)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh ha₀.le
  apply paddedLayeredChannel_eq_zero_of_kinetic_floor B F p hp hG hGsym hG₀ ha₀ hell b hpad m
  change E+L < a₀*q^2
  change E ≤ C*(N:ℝ)^2 at hEC
  have hSum : E+L < 2*C*(N:ℝ)^2 := by linarith only [hEC,hLK]
  exact hSum.trans_le (by dsimp only [C]; ring_nf at hbound ⊢; exact hbound)


/-- Choose the zero transverse phase and an admissible padding throughout
the lower quadratic energy window. -/
theorem eventually_exists_layeredWindingGoodPhase_lowKinetic
    (B F : UnitAddCircle → ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hBlo : ∀ z, a₀ ≤ B z) (hFlo : ∀ z, a₀ ≤ F z)
    {L : ℝ} (hL : 0 ≤ L)
    (R : Finset (Fin 4 → ℤ)) (hR : ∀ n ∈ R, n 0 ≠ 0) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ E ∈ Icc 0 ((a₀*(Real.pi/4)^2/2)*(N:ℝ)^2),
      ∃ (b : TransversePhase) (p : ℝ),
        0 ≤ p ∧ ∃ hell : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀,
          E+L < p*(2*Real.pi)^2 ∧ ∀ n ∈ R, ∀ m : ℤ,
            |b 0+2*Real.pi*(m:ℝ)+2*Real.pi*(windingCharacterIndex N n 1:ℝ)/2| ≤
              D*Real.sqrt (E+L+1)/N →
                (firstChannelL2Projection m).comp (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
                  hG hGsym p ha₀ hell b 0 E L 0).starProjection = 0 := by
  filter_upwards [eventually_layeredWinding_no_dangerousChannel_of_low_energy B F hG hGsym hG₀
    ha₀ hL hD.le R hR] with N hN
  intro E hE
  obtain ⟨p,hp,hell,hpad⟩ := exists_layeredPadding_above_shell B F ha₀ hBlo hFlo E L
  exact ⟨0,p,hp,hell,hpad,hN E hE.1 hE.2 0 p hp hell hpad⟩
end PeriodicAcoustic.Class41