import PeriodicAcoustic.Class41FastWindingApproximation
import PeriodicAcoustic.Class41LayeredShellCommutator
import PeriodicAcoustic.Class38PaddedTraceTails
import PeriodicAcoustic.UniformAxialDrift

/-! Removing the dangerous slice of first-transverse channels provides
an energy-independent bound on the norm of one compressed winding. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem paddedLayeredField_diag (B F : UnitAddCircle → ℝ) (d : ℝ)
    (x : Cell) (i : Fin 3) :
    stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0 x i i =
      ![d,B (x 2),F (x 2)] i := by
  let G := layeredTransverseMatrix B 0 F (transversePoint x)
  change paddedTransverseMatrix d G i i = _
  fin_cases i
  · exact paddedTransverseMatrix_zero_zero d G
  · change paddedTransverseMatrix d G (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  · change paddedTransverseMatrix d G (1 : Fin 2).succ (1 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl

/-- Every shell window admits axial padding above the first nonzero axial
energy, with a fixed ellipticity floor from the transverse profiles. -/
theorem exists_layeredPadding_above_shell (B F : UnitAddCircle → ℝ)
    {a : ℝ} (ha : 0 < a) (hB : ∀ z, a ≤ B z) (hF : ∀ z, a ≤ F z)
    (E L : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧
      RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a ∧
      E+L < d*(2*Real.pi)^2 := by
  let p : ℝ := (2*Real.pi)^2
  have hp : 0 < p := by dsimp only [p]; positivity
  let d : ℝ := max a ((E+L+1)/p)
  have had : a ≤ d := le_max_left _ _
  have hhi : (E+L+1)/p ≤ d := le_max_right _ _
  refine ⟨d,ha.le.trans had,?_,?_⟩
  · intro x v
    have hterm (i : Fin 3) :
        a*(v i)^2 ≤
          stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0 x i i*(v i*v i) := by
      rw [paddedLayeredField_diag B F d x i,← pow_two]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      fin_cases i
      · exact had
      · exact hB (x 2)
      · exact hF (x 2)
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [stationary_layered_diagonal B F d x i j hji.symm,zero_mul]
    · simp
  · have hh := (div_le_iff₀ hp).mp hhi
    change E+L < d*p
    linarith only [hh]

/-- The finite winding bounds in physical momentum include the same
`2π` factor as the shifted Fourier derivative. -/
theorem exists_physical_winding_bounds (S : Finset (Fin 4 → ℤ))
    (hS : ∀ n ∈ S, n 0 ≠ 0) :
    ∃ W > 0, ∃ Nseed : ℕ, ∀ N ≥ Nseed, ∀ n ∈ S,
      Real.pi*(N:ℝ) ≤ |2*Real.pi*(windingCharacterIndex N n 1 : ℝ)| ∧
      |2*Real.pi*(windingCharacterIndex N n 1 : ℝ)| ≤ W*N := by
  obtain ⟨A,hA,hwind⟩ := eventually_linear_windingCharacterIndex_bounds S hS
  obtain ⟨Nseed,hNseed⟩ := eventually_atTop.mp hwind
  refine ⟨2*Real.pi*A,by positivity,Nseed,?_⟩
  intro N hN n hn
  obtain ⟨hlo,hhi⟩ := hNseed N hN n hn
  have hpi : 0 ≤ 2*Real.pi := by positivity
  rw [abs_mul,abs_of_nonneg hpi]
  constructor
  · calc
      Real.pi*(N:ℝ) = (2*Real.pi)*((N:ℝ)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hpi
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hhi hpi

/-- In the unlinked geometry the padded transverse shell has the same
projection in every axial row. -/
theorem paddedTransverseRowShellProjection_unlinked_eq_zero_row
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (d : ℝ) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField (fun _ => d) G 0) a)
    (b : TransversePhase) (E L : ℝ) (r : ℤ) :
    (paddedTransverseRowShell G hG hGsym d ha hell b 0 E L r).starProjection =
      (paddedTransverseRowShell G hG hGsym d ha hell b 0 E L 0).starProjection := by
  have hphase (j : ℤ) : shiftedTransversePhase b 0 j = b := by
    funext i
    simp [shiftedTransversePhase]
  let A := stationaryField (fun _ => d) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let P (t : TransversePhase) := realFibreSpectralShellProjection A hA a ha hell
    (stationaryField_symmetric _ _ _ hGsym) (linkedPhase t 0 0) (E-L) (E+L)
  exact congrArg P ((hphase r).trans (hphase 0).symm)

/-- A winding of size at least `wmin*N` has small compression once all
channels in its dangerous interval are absent. Both phase-selection
regimes can supply the same channel-vanishing premise. -/
theorem layeredShell_shift_opNorm_le_of_dangerousChannels
    (B F : UnitAddCircle → ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (d : ℝ) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x : Cell, (B (x 2) : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (hinve : ∀ x y : Cell, x 2 = y 2 → e x = e y)
    (b : TransversePhase) (wind : ℤ) (E : ℝ) {L N wmin D : ℝ}
    (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hN : 0 < N) (hwmin : 0 < wmin) (hD : 0 < D)
    (hwind : wmin*N ≤ |2*Real.pi*(wind:ℝ)|)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax)
    (hDeriv : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hFmax : ∀ z, |F z| ≤ Fmax)
    (hclear : ∀ m : ℤ, |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(wind:ℝ))/2| ≤
        D*Real.sqrt (E+L+1)/N →
      (firstChannelL2Projection m).comp
        (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
          hG hGsym d ha hell b 0 E L 0).starProjection = 0)
    (r m : ℤ) :
    let Q (j : ℤ) := (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
      hG hGsym d ha hell b 0 E L j).starProjection
    ‖(Q r).comp ((smoothL2Mul e he).comp ((characterL2Mul (firstChannelCharacter wind)).comp
      (Q m)))‖ ≤ (2*L*Hmax+2*Fmax*Dmax/Real.sqrt a)/(2*wmin*D) := by
  dsimp only
  let G : TransverseCell → Fin 2 → Fin 2 → ℝ := layeredTransverseMatrix B 0 F
  change ‖(paddedTransverseRowShell G hG hGsym d ha hell b 0 E L r).starProjection.comp
    ((smoothL2Mul e he).comp ((characterL2Mul (firstChannelCharacter wind)).comp
      (paddedTransverseRowShell G hG hGsym d ha hell b 0 E L m).starProjection))‖ ≤ _
  rw [paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym d ha hell b E L r,
    paddedTransverseRowShellProjection_unlinked_eq_zero_row G hG hGsym d ha hell b E L m]
  let A := stationaryField (fun _ => d) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
  let W := paddedTransverseRowShell G hG hGsym d ha hell b 0 E L 0
  let z := Real.sqrt (E+L+1)
  let w := 2*Real.pi*(wind:ℝ)
  let δ := 2*wmin*D*z
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ E+L+1 := by linarith only [hEL]
    simpa only [z,Real.sqrt_one] using Real.sqrt_le_sqrt h1
  have hz : 0 < z := zero_lt_one.trans_le hz1
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hA₁ (x : Cell) : A x 1 1 = B (x 2) := paddedLayeredField_diag B F d x 1
  have hA₂ (x : Cell) : A x 2 2 = F (x 2) := paddedLayeredField_diag B F d x 2
  have hF0 : 0 ≤ Fmax := (abs_nonneg _).trans (hFmax 0)
  have hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax := by
    apply fieldEntryCLM_norm_le_of_ae_bound _ _ _ _ hF0
    exact Eventually.of_forall (fun x => hA₂ x ▸ hFmax (x 2))
  have hk : k 1 = b 0 := by
    change shiftedTransversePhase b 0 0 0 - (0 : TransversePhase) 0 * 0 = _
    simp [shiftedTransversePhase]
  have hgood (n : ℤ) :
      δ ≤ |(2*Real.pi*((n+wind:ℤ):ℝ)+k 1)^2-(2*Real.pi*(n:ℝ)+k 1)^2| ∨
      ∀ u : CellL2, u ∈ W → physicalFirstChannel n u → u = 0 := by
    let q := 2*Real.pi*(n:ℝ)+b 0
    by_cases hnear : |q+w/2| ≤ D*z/N
    · right
      intro u hu hchan
      have h := hclear n (by simpa only [q, w, z, add_comm (b 0)] using hnear)
      have heq := congrArg (fun P : CellL2 →L[ℂ] CellL2 => P u) h
      have hPu : W.starProjection u = u := W.starProjection_eq_self_iff.mpr hu
      change firstChannelL2Projection n (W.starProjection u) = 0 at heq
      rw [hPu,(firstChannelL2Projection_eq_self_iff _ _).mpr hchan] at heq
      exact heq
    · left
      have hFactor :
          (2*Real.pi*((n+wind:ℤ):ℝ)+k 1)^2-(2*Real.pi*(n:ℝ)+k 1)^2 =
            (2*w)*(q+w/2) := by
        rw [hk,Int.cast_add]
        dsimp only [w,q]
        ring
      rw [hFactor,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      calc
        δ = (2*(wmin*N))*(D*z/N) := by dsimp only [δ]; field_simp [hN.ne']
        _ ≤ (2*|w|)*|q+w/2| := mul_le_mul
          (mul_le_mul_of_nonneg_left hwind (by norm_num)) (le_of_not_ge hnear)
          (by positivity) (by positivity)
  have hbound := layeredEnvelope_shell_shift_opNorm_le A hA a ha hell
    (stationaryField_symmetric _ _ _ hGsym) (stationary_layered_diagonal B F d)
    (stationary_layered_passiveInvariant_first B 0 F d) h e hs he
    (fun x => by rw [hA₁]; exact hfrac x) hstationary hinve (k := k) (l := k)
    (fun _ _ => rfl) wind E hL hEL hδ hH hDeriv hF hgood
  refine hbound.trans ?_
  have hAroot : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hH0 : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hDeriv0 : 0 ≤ Dmax := (norm_nonneg _).trans (hDeriv 0)
  have hgrad : Real.sqrt ((E+L)/a) ≤ z/Real.sqrt a := by
    rw [Real.sqrt_div hEL]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hAroot.le
  have hnum :
      2*L*Hmax+2*Real.sqrt ((E+L)/a)*Fmax*Dmax ≤
        (2*L*Hmax+2*Fmax*Dmax/Real.sqrt a)*z := by
    calc
      _ ≤ 2*L*Hmax*z+2*(z/Real.sqrt a)*Fmax*Dmax := by
        apply add_le_add (le_mul_of_one_le_right (by positivity) hz1)
        gcongr
      _ = _ := by ring
  calc
    _ ≤ ((2*L*Hmax+2*Fmax*Dmax/Real.sqrt a)*z)/δ :=
      div_le_div_of_nonneg_right hnum hδ.le
    _ = _ := by
      dsimp only [δ]
      field_simp [hwmin.ne', hD.ne', hz.ne']

end PeriodicAcoustic.Class41
