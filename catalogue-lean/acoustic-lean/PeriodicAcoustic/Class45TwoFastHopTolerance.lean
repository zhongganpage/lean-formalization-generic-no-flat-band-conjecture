import PeriodicAcoustic.Class45TwoFastShellPhaseAvoidance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The hop tolerance is fixed before the phase-area ratio and the
large first-scale threshold. The derivative budget is linear in d. -/

noncomputable section

open MeasureTheory Filter Set UnitAddTorus
open scoped ContDiff ENNReal BigOperators

namespace PeriodicAcoustic.Class45

open Class35 Class37 Class38 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A fixed finite list consumes less than the real phase box when
both the slow-to-fast ratio and the residual power of N are small. -/
theorem exists_twoFastPhaseBudget (n : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ η > 0, η ≤ min 1 ε ∧ ∃ N₀ : ℝ, ∀ N d : ℝ, 1 ≤ N → N₀ ≤ N →
      0 ≤ d → d ≤ η*N →
      n • ENNReal.ofReal (C*(N^(-1/3:ℝ)+Real.sqrt (d/N))) <
        (ENNReal.ofReal (2*Real.pi))^2 := by
  let P := (2*Real.pi)^2
  have hP : 0 < P := by dsimp only [P]; positivity
  let K := (n:ℝ)*C
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let t := P/(4*(K+1))
  have ht : 0 < t := by dsimp only [t]; positivity
  let η := min (min 1 ε) (t^2)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hpow : ∀ᶠ N : ℝ in atTop, N^(-1/3:ℝ) < t := by
    have hlim := tendsto_rpow_neg_atTop (show 0 < (1/3:ℝ) by norm_num)
    simpa only [neg_div] using hlim.eventually (Iio_mem_nhds ht)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hpow
  refine ⟨η,hη,min_le_left _ _,N₀,?_⟩
  intro N d hN hNN hd hdη
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hRatio : d/N ≤ η := (div_le_iff₀ hNpos).mpr hdη
  have hRoot : Real.sqrt (d/N) ≤ t := by
    rw [← Real.sqrt_sq ht.le]
    exact Real.sqrt_le_sqrt (hRatio.trans (min_le_right _ _))
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_pow (show 0 ≤ 2*Real.pi by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff hP).mpr
  change (n:ℝ)*(C*(N^(-1/3:ℝ)+Real.sqrt (d/N))) < P
  calc
    _ = K*(N^(-1/3:ℝ)+Real.sqrt (d/N)) := by dsimp only [K]; ring
    _ ≤ K*(2*t) := mul_le_mul_of_nonneg_left (by linarith only [hN₀ N hNN,hRoot]) hK
    _ ≤ (K+1)*(2*t) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = P/2 := by dsimp only [t]; field_simp; norm_num
    _ < P := by linarith only [hP]

/-- The separation radius needed for a prescribed norm tolerance
depends only on the uniform coefficient bounds and the tolerance. -/
theorem exists_twoFastHopToleranceRadius
    {L H F Q a₀ wmin τ : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (hF : 0 ≤ F) (hQ : 0 ≤ Q)
    (ha₀ : 0 < a₀) (hwmin : 0 < wmin) (hτ : 0 < τ) :
    ∃ D > 0, ∀ d E : ℝ, 1 ≤ d → 0 ≤ E+L →
      2*L*H+2*Real.sqrt ((E+L)/a₀)*F*(Q*d) ≤
        τ*(2*wmin*D*(d*Real.sqrt (E+L+1)+d^2)) := by
  let A := 2*L*H+2*F*Q/Real.sqrt a₀
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let D := (A+1)/(τ*(2*wmin))
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro d E hd hEL
  let S := d*Real.sqrt (E+L+1)+d^2
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hS : 1 ≤ S := by
    dsimp only [S]
    have hpd : 0 ≤ d*Real.sqrt (E+L+1) := by positivity
    have hsd : 1 ≤ d^2 := by simpa using (sq_le_sq₀ zero_le_one hd₀).mpr hd
    linarith only [hpd,hsd]
  have hS' : d*Real.sqrt (E+L+1) ≤ S := by
    dsimp only [S]
    exact le_add_of_nonneg_right (sq_nonneg d)
  have hRoot : Real.sqrt (E+L) ≤ Real.sqrt (E+L+1) := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_div hEL]
  calc
    _ = 2*L*H+(2*F*Q/Real.sqrt a₀)*(d*Real.sqrt (E+L)) := by ring
    _ ≤ (2*L*H)*S+(2*F*Q/Real.sqrt a₀)*S :=
      add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*L*H))
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hRoot hd₀).trans hS') (by positivity))
    _ = A*S := by dsimp only [A]; ring
    _ ≤ (A+1)*S := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hS)
    _ = _ := by dsimp only [D,S]; field_simp [hτ.ne',hwmin.ne']

/-- A linear derivative cap on the physical envelope and the common
phase separation produce the prescribed compressed-hop norm. -/
theorem tiltedLayered_shell_compensatedHop_opNorm_le_of_derivativeCap
    (p : ℝ) (B F : UnitAddCircle → ℝ) (c : ℝ)
    (hA : BoundedField (tiltedLayeredField (fun _ => p) B F c))
    (hA₀ : BoundedField (tiltedLayeredField (fun _ => p) B F 0))
    {a a₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hell : RealElliptic (tiltedLayeredField (fun _ => p) B F c) a)
    (hell₀ : RealElliptic (tiltedLayeredField (fun _ => p) B F 0) a₀)
    (hAs : ∀ x i j, tiltedLayeredField (fun _ => p) B F c x i j =
      tiltedLayeredField (fun _ => p) B F c x j i)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (tiltedLayeredField (fun _ => p) B F 0 x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (hEinv : ∀ x y : Cell, x 2 = y 2 → e x = e y)
    (k : Phase) (r s : ℤ) (E : ℝ) {L ρ H Q Fmax τ : ℝ}
    (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hρ : 0 < ρ)
    (hH : ∀ x, ‖h x‖ ≤ H)
    (hCap : ∀ x, ‖scalarMomentum 2 h x‖ + |c*(2*Real.pi*(r:ℝ))+2*Real.pi*s| * H ≤ Q)
    (hF : ‖fieldEntryCLM (tiltedLayeredField (fun _ => p) B F 0) hA₀ 2 2‖ ≤ Fmax)
    (hτ : 2*L*H+2*Real.sqrt ((E+L)/a₀)*Fmax*Q ≤ τ*ρ)
    (hgood : ∀ m : ℤ,
      ρ ≤ |2*Real.pi*(r:ℝ)*(2*(2*Real.pi*(m:ℝ)+k 1)+2*Real.pi*r)| ∨
      ∀ u : CellL2,
        u ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => p) B F c)
          hA a ha hell hAs k (E-L) (E+L) → physicalFirstChannel m u → u = 0) :
    let P := realFibreSpectralShellProjection (tiltedLayeredField (fun _ => p) B F c)
      hA a ha hell hAs k (E-L) (E+L)
    ‖P.comp ((smoothL2Mul e he).comp ((characterL2Mul ![0,r,s]).comp P))‖ ≤ τ := by
  let δ := c*(2*Real.pi*(r:ℝ))+2*Real.pi*s
  have hD (x : Cell) : ‖scalarMomentum 2 h x‖ ≤ Q-|δ| * H :=
    (le_sub_iff_add_le).mpr (hCap x)
  have hNorm := tiltedLayered_shell_compensatedHop_opNorm_le p B F c hA hA₀ ha ha₀
    hell hell₀ hAs h e hs he hfrac hstationary hEinv k r s E hL hEL hρ hH hD hF hgood
  dsimp only at hNorm ⊢
  apply hNorm.trans
  apply (div_le_iff₀ hρ).mpr
  have hId : Q-|δ| * H+|δ| * H = Q := sub_add_cancel _ _
  change 2*L*H+2*Real.sqrt ((E+L)/a₀)*Fmax*(Q-|δ| * H+|δ| * H) ≤ τ*ρ
  rwa [hId]

/-- For a fixed separation budget and retained list, the source scale
condition M ≤ ηN implies a common phase uniformly at every energy. -/
theorem exists_twoFastPhysical_eventually_goodShellPhase
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L W wmin D : ℝ}
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (hW : 0 ≤ W) (hwmin : 0 < wmin) (hD : 0 ≤ D)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {ι : Type} (I : Finset ι) :
    ∃ η > 0, ∃ N₀ : ℝ, ∀ (N M : ℕ) (E c : ℝ), N₀ ≤ (N:ℝ) → (M:ℝ) ≤ η*N →
      ∀ w : ι → ℝ, (∀ i ∈ I, wmin*N ≤ |w i| ∧ |w i| ≤ W*N) →
        ∃ z ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi),
          ∀ (p : ℝ), 0 ≤ p → E+L < p*(2*Real.pi)^2 →
          ∀ {a a₀ : ℝ} (ha : 0 < a) (_ha₀ : 0 < a₀)
            (hell : RealElliptic (tiltedLayeredField (fun _ => p) B F c) a)
            (_hell₀ : RealElliptic (stationaryField (fun _ => p) (layeredTransverseMatrix B 0 F) 0) a₀)
            (hA : BoundedField (tiltedLayeredField (fun _ => p) B F c))
            (hAs : ∀ x i j, tiltedLayeredField (fun _ => p) B F c x i j =
              tiltedLayeredField (fun _ => p) B F c x j i),
            ∀ i ∈ I, ∀ m : ℤ,
              let q := z.1+2*Real.pi*(m:ℝ)
              let d := (M:ℝ)+1
              let ρ := 2*wmin*D*(d*Real.sqrt (E+L+1)+d^2)
              ρ ≤ |w i*(2*q+w i)| ∨ ∀ x : CellL2,
                x ∈ realFibreSpectralShell (tiltedLayeredField (fun _ => p) B F c)
                  hA a ha hell hAs (linkedPhase ![z.1,z.2] 0 0) (E-L) (E+L) →
                  physicalFirstChannel m x → x = 0 := by
  obtain ⟨ε,hε,C,hC,T,hT,hPhase⟩ := exists_twoFastPhysical_goodShellPhase B F hB hF hBs hFs
    hFlo hFbounds hBmin hBbounds hL hW hwmin hD hG hGsym hG₀
  obtain ⟨η,hη,hηε,N₀,hBudget⟩ := exists_twoFastPhaseBudget I.card hC hε
  let N₁ := max (max (max 1 N₀) (Real.sqrt T)) (2/η)
  refine ⟨η/2,by positivity,N₁,?_⟩
  intro N M E c hN₁ hM w hw
  have hNcore : max (max 1 N₀) (Real.sqrt T) ≤ (N:ℝ) := (le_max_left _ _).trans hN₁
  have hNsmall : max 1 N₀ ≤ (N:ℝ) := (le_max_left _ _).trans hNcore
  have hN : 1 ≤ (N:ℝ) := (le_max_left _ _).trans hNsmall
  have hNN₀ : N₀ ≤ (N:ℝ) := (le_max_right _ _).trans hNsmall
  have hNT : Real.sqrt T ≤ (N:ℝ) := (le_max_right _ _).trans hNcore
  have hTN : T ≤ (N:ℝ)^2 := by
    simpa only [Real.sq_sqrt hT] using
      (sq_le_sq₀ (Real.sqrt_nonneg T) (Nat.cast_nonneg N)).mpr hNT
  have hNη : 2/η ≤ (N:ℝ) := (le_max_right _ _).trans hN₁
  have hd : (M:ℝ)+1 ≤ η*N := by
    have hNη' := (div_le_iff₀ hη).mp hNη
    nlinarith only [hNη',hM]
  have hd₀ : 0 ≤ (M:ℝ)+1 := by positivity
  have hdε : (M:ℝ)+1 ≤ min 1 ε*N := hd.trans (mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg N))
  exact hPhase N ((M:ℝ)+1) E c hN hTN hd₀ hdε I w hw (hBudget N _ hN hNN₀ hd₀ hd)

/-- The actual modulated envelope has a derivative cap linear in M+1.
The first fast rate enters only through the bounded compensated phase. -/
theorem compensatedLastEnvelope_derivativeCap
    (h : Cell → ℂ) (hs : SmoothPeriodicScalar h)
    (c : ℝ) (N M : ℕ) {k : ℤ} (hk : |(k:ℝ)+c*N| ≤ 1/2) (r ℓ j : ℤ)
    {H D : ℝ} (hH : ∀ x, ‖h x‖ ≤ H) (hD : ∀ x, ‖scalarMomentum 2 h x‖ ≤ D) :
    let hM (x : Cell) := h x*mFourier ![0,0,(M:ℤ)*j] x
    let Q := D+2*Real.pi*|(j:ℝ)| * H + 2*Real.pi*(|c| * |(r:ℝ)|+|(ℓ:ℝ)|/2)*H
    (∀ x, ‖hM x‖ ≤ H) ∧
      ∀ x, ‖scalarMomentum 2 hM x‖ + |compensatedPhaseShift c N k r ℓ| * H ≤ Q*((M:ℝ)+1) := by
  have hH₀ := (norm_nonneg _).trans (hH 0)
  have hD₀ := (norm_nonneg _).trans (hD 0)
  have hδ := compensatedPhaseShift_abs_le c N hk r ℓ
  dsimp only
  constructor
  · intro x
    rw [norm_mul]
    have hm : ‖mFourier ![0,0,(M:ℤ)*j] x‖ ≤ 1 :=
      ((mFourier _).norm_coe_le_norm x).trans_eq mFourier_norm
    calc
      _ ≤ ‖h x‖*1 := mul_le_mul_of_nonneg_left hm (norm_nonneg (h x))
      _ ≤ H := by simpa only [mul_one] using hH x
  · intro x
    have hDM := scalarMomentum_lastModulated_norm_le h hs M j x (hH x) (hD x)
    let A := 2*Real.pi*|(j:ℝ)| * H
    let C := 2*Real.pi*(|c| * |(r:ℝ)|+|(ℓ:ℝ)|/2)*H
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    calc
      _ ≤ (D+2*Real.pi*(M:ℝ) * |(j:ℝ)| * H)+C :=
        add_le_add hDM (mul_le_mul_of_nonneg_right hδ hH₀)
      _ = D+(M:ℝ)*A+C := by dsimp only [A]; ring
      _ ≤ (D+A+C)*((M:ℝ)+1) := by
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hD₀,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hC,hA]

end PeriodicAcoustic.Class45
