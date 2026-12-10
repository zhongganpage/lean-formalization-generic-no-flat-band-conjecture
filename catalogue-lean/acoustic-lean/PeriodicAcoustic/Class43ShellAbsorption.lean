import PeriodicAcoustic.Class43FastOscillation
import PeriodicAcoustic.ComplexPencilInvertibility
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-! Shell compression and squared-inverse absorption for the Class 43
fast comparison, with the inverse measured in physical L². -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

/-- The fast multiplier on physical L². -/
def fastEnvelopeMultiplier (q : Index) (N : ℕ) (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) :
    CellL2 →L[ℂ] CellL2 :=
  (characterL2Mul ((N : ℤ) • q)).comp (smoothL2Mul f hf)

/-- A physical subspace whose vectors lift to one real weak fibre with
a common upper Rayleigh bound. -/
def FibreRayleighCeiling (A : Field) (k : Phase) (B : ℝ) (W : Submodule ℂ CellL2) : Prop :=
  ∀ v ∈ W, ∃ u : FormVector k, u.val = v ∧ (weakForm A u u).re ≤ B * ‖u.val‖^2

/-- The full operator norm of a fast multiplier between two shell
projections follows from the Rayleigh ceilings. This does not depend on
the dimensions or eigenvalue multiplicities of the two shells. -/
theorem smooth_fast_shell_compression_le {A : Field} (hA : BoundedField A)
    {a B : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (hB : 0 ≤ B)
    (k : Phase) (W Z : Submodule ℂ CellL2)
    [W.HasOrthogonalProjection] [Z.HasOrthogonalProjection]
    (hW : FibreRayleighCeiling A k B W) (hZ : FibreRayleighCeiling A k B Z)
    (q : Index) (j : Fin 3) (N : ℕ) (hN : 0 < N) (hq : q j ≠ 0)
    (f : Cell → ℂ) (hf : SmoothPeriodicScalar f) :
    let M := ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖
    let Mj := ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖
    ‖W.starProjection.comp ((fastEnvelopeMultiplier q N f hf).comp Z.starProjection)‖ ≤
      ((2*M+Mj)*Real.sqrt (B/a+1)) / (2*Real.pi*(N : ℝ)*|(q j : ℝ)|) := by
  let C := ((2 * ‖(⟨f,hf.continuous⟩ : C(Cell, ℂ))‖ +
    ‖(⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩ : C(Cell, ℂ))‖) *
    Real.sqrt (B/a+1)) / (2*Real.pi*(N : ℝ)*|(q j : ℝ)|)
  change _ ≤ C
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro x y hx hy
  obtain ⟨u,hu,hbu⟩ := hZ (Z.starProjection x) (Z.starProjection_apply_mem x)
  obtain ⟨v,hv,hbv⟩ := hW (W.starProjection y) (W.starProjection_apply_mem y)
  change (inner ℂ (W.starProjection (fastEnvelopeMultiplier q N f hf (Z.starProjection x))) y).re ≤ C
  have hp : inner ℂ (W.starProjection (fastEnvelopeMultiplier q N f hf (Z.starProjection x))) y =
      inner ℂ (fastEnvelopeMultiplier q N f hf (Z.starProjection x)) (W.starProjection y) :=
    W.starProjection_isSymmetric _ _
  rw [hp,← RCLike.re_eq_complex_re,inner_re_symm,RCLike.re_eq_complex_re,← hu,← hv]
  apply (Complex.re_le_norm _).trans
  have h := smooth_fast_character_pairing_le_of_rayleighCeiling
    hA ha hell hB q j N hN hq f hf v u hbv hbu
  calc
    _ ≤ C * ‖v.val‖ * ‖u.val‖ := by
      convert h using 1 <;> first | rfl | ring
    _ ≤ C * 1 * 1 := by
      rw [hu,hv]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left ((W.norm_starProjection_apply_le y).trans_eq hy) hC)
        ((Z.norm_starProjection_apply_le x).trans_eq hx) (norm_nonneg _) (by positivity)
    _ = C := by rw [mul_one,mul_one]

section SquareAbsorption

variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The two row tails and the compressed bridge control the physically
sandwiched perturbation. The trace maps are contractions. -/
theorem shell_sandwich_norm_le (R : H →L[ℂ] H)
    (P : H →L[ℂ] F) (J : F →L[ℂ] H) (K χ : F →L[ℂ] F)
    (hP : ‖P‖ ≤ 1) (hJ : ‖J‖ ≤ 1) (hχ : ‖χ‖ ≤ 1)
    {δL δR σ : ℝ} (hL : ‖(R.comp J).comp (1-χ)‖ ≤ δL)
    (hR : ‖(1-χ).comp (P.comp R)‖ ≤ δR)
    (hσ : ‖χ.comp (K.comp χ)‖ ≤ σ) :
    ‖(R.comp (J.comp (K.comp P))).comp R‖ ≤
      ‖R‖^2 * σ + ‖R‖ * ‖K‖ * (δL+δR) := by
  let L := R.comp J
  let U := P.comp R
  let X := L.comp ((χ.comp (K.comp χ)).comp U)
  let Y := (L.comp (1-χ)).comp (K.comp U)
  let Z := L.comp (χ.comp (K.comp ((1-χ).comp U)))
  have hsplit : (R.comp (J.comp (K.comp P))).comp R = X+Y+Z := by
    ext x
    simp only [X,Y,Z,L,U,ContinuousLinearMap.comp_apply,add_apply,sub_apply,
      one_apply_eq_self,map_sub]
    abel
  have hσ₀ : 0 ≤ σ := (norm_nonneg _).trans hσ
  have hδL₀ : 0 ≤ δL := (norm_nonneg _).trans hL
  have hLb : ‖L‖ ≤ ‖R‖ := (R.opNorm_comp_le J).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ (norm_nonneg R))
  have hUb : ‖U‖ ≤ ‖R‖ := (P.opNorm_comp_le R).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg R))
  have hX : ‖X‖ ≤ ‖R‖*(σ*‖R‖) := by
    calc
      ‖X‖ ≤ ‖L‖ * ‖(χ.comp (K.comp χ)).comp U‖ := L.opNorm_comp_le _
      _ ≤ ‖L‖ * (‖χ.comp (K.comp χ)‖ * ‖U‖) := by
        gcongr
        exact (χ.comp (K.comp χ)).opNorm_comp_le U
      _ ≤ _ := by gcongr
  have hY : ‖Y‖ ≤ δL*(‖K‖*‖R‖) := by
    calc
      ‖Y‖ ≤ ‖L.comp (1-χ)‖ * ‖K.comp U‖ := (L.comp (1-χ)).opNorm_comp_le _
      _ ≤ ‖L.comp (1-χ)‖ * (‖K‖*‖U‖) := by
        gcongr
        exact K.opNorm_comp_le U
      _ ≤ _ := by gcongr
  have hZ : ‖Z‖ ≤ ‖R‖*(1*(‖K‖*δR)) := by
    calc
      ‖Z‖ ≤ ‖L‖ * ‖χ.comp (K.comp ((1-χ).comp U))‖ := L.opNorm_comp_le _
      _ ≤ ‖L‖ * (‖χ‖ * ‖K.comp ((1-χ).comp U)‖) := by
        gcongr
        exact χ.opNorm_comp_le _
      _ ≤ ‖L‖ * (‖χ‖ * (‖K‖ * ‖(1-χ).comp U‖)) := by
        gcongr
        exact K.opNorm_comp_le _
      _ ≤ _ := by gcongr
  rw [hsplit]
  exact (norm_add_le_of_le (norm_add_le_of_le hX hY) hZ).trans_eq (by ring)

variable [CompleteSpace H]

private theorem small_square_isUnit (T : H →L[ℂ] H) (h : ‖T*T‖ < 1) :
    IsUnit (1+T) := by
  have hU : IsUnit (1-T*T) := (Units.oneSub (T*T) h).isUnit
  have hprod : (1+T)*(1-T) = 1-T*T := by noncomm_ring
  have hc : Commute (1+T) (1-T) := by
    change (1+T)*(1-T) = (1-T)*(1+T)
    noncomm_ring
  exact (hc.isUnit_mul_iff.mp (hprod.symm ▸ hU)).1

/-- The perturbation is absorbable even when the ordinary first-order
Neumann test for `R*K` is unavailable. -/
theorem squareAbsorption_isUnit (R K : H →L[ℂ] H)
    (h : ‖R*K*R‖*‖K‖ < 1) : IsUnit (1+R*K) := by
  apply small_square_isUnit
  rw [← mul_assoc]
  exact (norm_mul_le _ _).trans_lt h

/-- The algebraic squared-inverse formula for the corrected physical
inverse. -/
theorem squareAbsorption_resolvent_eq (R K : H →L[ℂ] H)
    (h : ‖R*K*R‖*‖K‖ < 1) :
    Ring.inverse (1+R*K)*R = Ring.inverse (1-(R*K)*(R*K))*(R-R*K*R) := by
  let T := R*K
  have hT : ‖T*T‖ < 1 := by
    change ‖(R*K)*(R*K)‖ < 1
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans_lt h
  have hS : IsUnit (1-T*T) := (Units.oneSub (T*T) hT).isUnit
  have hU : IsUnit (1+T) := small_square_isUnit T hT
  have hp : (1-T)*(1+T) = 1-T*T := by noncomm_ring
  have hi : Ring.inverse (1+T) = Ring.inverse (1-T*T)*(1-T) := by
    calc
      _ = Ring.inverse (1-T*T)*((1-T*T)*Ring.inverse (1+T)) := by
        rw [← mul_assoc,Ring.inverse_mul_cancel _ hS,one_mul]
      _ = _ := by
        rw [← hp,mul_assoc (1-T),Ring.mul_inverse_cancel _ hU,mul_one]
  change Ring.inverse (1+T)*R = Ring.inverse (1-T*T)*(R-T*R)
  rw [hi,mul_assoc,sub_mul,one_mul]

end SquareAbsorption

section ValueSpace

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- The bounded inverse of the reference form, tested on physical
forcing and evaluated on physical values. -/
def valueSpaceReferenceInverse (D : G ≃L[ℂ] G) (V : G →L[ℂ] H) : H →L[ℂ] H :=
  V.comp (D.symm.toContinuousLinearMap.comp V.adjoint)

/-- A bounded perturbation acting on values is absorbed by the squared
physical inverse condition. No uniform bound for the graph inverse enters. -/
theorem valueSpace_squareAbsorption_injective (D : G ≃L[ℂ] G) (V : G →L[ℂ] H)
    (K : H →L[ℂ] H)
    (h : let R := valueSpaceReferenceInverse D V; ‖R*K*R‖*‖K‖ < 1) :
    Function.Injective (D.toContinuousLinearMap + V.adjoint.comp (K.comp V)) := by
  let R := valueSpaceReferenceInverse D V
  have hU := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (squareAbsorption_isUnit R K h)).1
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  have he : D u + V.adjoint (K (V u)) = 0 := hu
  have hv : (1+R*K) (V u) = 0 := by
    have he' := congrArg (fun x => V (D.symm x)) he
    change V (D.symm (D u + V.adjoint (K (V u)))) = V (D.symm 0) at he'
    simp only [map_add,D.symm_apply_apply,map_zero] at he'
    change V u + V (D.symm (V.adjoint (K (V u)))) = 0
    exact he'
  have hz := hU (hv.trans (map_zero _).symm)
  rw [hz,map_zero,map_zero,add_zero] at he
  exact D.map_eq_zero_iff.mp he

/-- The complete square comparison with both shell tails and a discarded
bounded remainder, stated on the weak graph. -/
theorem valueSpace_squareAbsorption_of_trace_bounds
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : G ≃L[ℂ] G) (V : G →L[ℂ] H) (P : H →L[ℂ] F) (J : F →L[ℂ] H)
    (K χ : F →L[ℂ] F) (T : H →L[ℂ] H) (hP : ‖P‖ ≤ 1) (hJ : ‖J‖ ≤ 1) (hχ : ‖χ‖ ≤ 1)
    {δL δR σ ε : ℝ}
    (hL : ‖((valueSpaceReferenceInverse D V).comp J).comp (1-χ)‖ ≤ δL)
    (hR : ‖(1-χ).comp (P.comp (valueSpaceReferenceInverse D V))‖ ≤ δR)
    (hσ : ‖χ.comp (K.comp χ)‖ ≤ σ) (hε : ‖T‖ ≤ ε)
    (hsmall : let R := valueSpaceReferenceInverse D V
      (‖R‖^2 * σ + ‖R‖ * ‖K‖ * (δL+δR) + ‖R‖^2 * ε) * (‖K‖+ε) < 1) :
    Function.Injective (D.toContinuousLinearMap +
      V.adjoint.comp ((J.comp (K.comp P) + T).comp V)) := by
  let R := valueSpaceReferenceInverse D V
  let K₀ := J.comp (K.comp P)
  have hk : ‖K₀‖ ≤ ‖K‖ := calc
    _ ≤ ‖J‖ * ‖K.comp P‖ := J.opNorm_comp_le _
    _ ≤ ‖J‖ * (‖K‖*‖P‖) := mul_le_mul_of_nonneg_left (K.opNorm_comp_le P) (norm_nonneg _)
    _ ≤ 1 * (‖K‖*1) := by gcongr
    _ = _ := by rw [mul_one,one_mul]
  have hK : ‖K₀+T‖ ≤ ‖K‖+ε := (norm_add_le _ _).trans (add_le_add hk hε)
  have hs : ‖R*K₀*R‖ ≤ ‖R‖^2 * σ + ‖R‖ * ‖K‖ * (δL+δR) :=
    shell_sandwich_norm_le R P J K χ hP hJ hχ hL hR hσ
  have ht : ‖R*T*R‖ ≤ ‖R‖^2 * ε := calc
    _ ≤ (‖R‖*‖T‖)*‖R‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le R T)
    _ ≤ (‖R‖*ε)*‖R‖ := by gcongr
    _ = _ := by ring
  have hsum : ‖R*(K₀+T)*R‖ ≤
      ‖R‖^2 * σ + ‖R‖ * ‖K‖ * (δL+δR) + ‖R‖^2 * ε := by
    rw [mul_add,add_mul]
    exact norm_add_le_of_le hs ht
  apply valueSpace_squareAbsorption_injective
  change ‖R*(K₀+T)*R‖ * ‖K₀+T‖ < 1
  exact (mul_le_mul hsum hK (norm_nonneg _) ((norm_nonneg _).trans hsum)).trans_lt hsmall

end ValueSpace

/-- A verified squared comparison at a single complex phase gives
omission at a real phase for the original conductivity fibre. -/
theorem not_flat_of_valueSpace_squareAbsorption (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ)
    (D : formGraph 0 ≃L[ℂ] formGraph 0) (K : CellL2 →L[ℂ] CellL2)
    (hD : complexFormPencil A hA E z = D.toContinuousLinearMap +
      (formGraphValue 0).adjoint.comp (K.comp (formGraphValue 0)))
    (h : let R := valueSpaceReferenceInverse D (formGraphValue 0); ‖R*K*R‖*‖K‖ < 1) :
    ¬ Flat A E := by
  apply not_flat_of_complex_injective A hA a ha hell E z
  rw [hD]
  exact valueSpace_squareAbsorption_injective D (formGraphValue 0) K h

/-- An estimate of order `sqrt(E+B)/N` is uniformly below any prescribed
positive tolerance on a sufficiently short quadratic energy window. -/
theorem sqrt_energy_div_le_on_quadratic_window {B C ε : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ η > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ E ∈ Icc 0 (η*(N:ℝ)^2),
      C*Real.sqrt (E+B)/(N:ℝ) ≤ ε := by
  let s := ε/(2*(C+1))
  have hC₁ : 0 < C+1 := by positivity
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (Real.sqrt B/s)
  have hN₀pos : (0:ℝ) < N₀ :=
    (div_nonneg (Real.sqrt_nonneg _) hs.le).trans_lt hN₀
  refine ⟨s^2,sq_pos_of_pos hs,N₀,by exact_mod_cast hN₀pos,?_⟩
  intro N hN E hE
  have hNR : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos := hN₀pos.trans_le hNR
  have hsB : Real.sqrt B ≤ s*(N:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp (hN₀.le.trans hNR)
  have hBB := (sq_le_sq₀ (Real.sqrt_nonneg B) (mul_nonneg hs.le hNpos.le)).mpr hsB
  rw [Real.sq_sqrt hB,mul_pow] at hBB
  have hsq : E+B ≤ (2*s*(N:ℝ))^2 := by
    calc
      _ ≤ s^2*(N:ℝ)^2+s^2*(N:ℝ)^2 := add_le_add hE.2 hBB
      _ ≤ _ := by nlinarith only [sq_nonneg (s*(N:ℝ))]
  have hroot : Real.sqrt (E+B) ≤ 2*s*(N:ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rwa [Real.sq_sqrt (add_nonneg hE.1 hB)]
  have hcap : C*(2*s) ≤ ε := by
    calc
      _ ≤ (C+1)*(2*s) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by
        dsimp [s]
        field_simp [hC₁.ne']
  apply (div_le_iff₀ hNpos).mpr
  calc
    C*Real.sqrt (E+B) ≤ C*(2*s*(N:ℝ)) := mul_le_mul_of_nonneg_left hroot hC
    _ = (C*(2*s))*(N:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcap hNpos.le

/-- A uniform background allowance and an oscillatory sandwich estimate
give a growing omission window. The comparison may choose a new complex
phase and a new reference form at each tensor and energy. -/
theorem noFlatOn_quadratic_window_of_value_sandwich
    (A : ℕ → Field) (hA : ∀ N, BoundedField (A N)) (a : ℝ) (ha : 0 < a)
    (hell : ∀ N, RealElliptic (A N) a)
    {B C δ M η₀ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 0 ≤ M) (hη₀ : 0 < η₀)
    (hδ : δ*M < 1)
    (hcomparison : ∀ N : ℕ, 0 < N → ∀ E ∈ Icc 0 (η₀*(N:ℝ)^2),
      ∃ (z : Fin 3 → ℂ) (D : formGraph 0 ≃L[ℂ] formGraph 0) (K : CellL2 →L[ℂ] CellL2),
        complexFormPencil (A N) (hA N) E z = D.toContinuousLinearMap +
          (formGraphValue 0).adjoint.comp (K.comp (formGraphValue 0)) ∧ ‖K‖ ≤ M ∧
        (let R := valueSpaceReferenceInverse D (formGraphValue 0)
         ‖R*K*R‖ ≤ δ + C*Real.sqrt (E+B)/(N:ℝ))) :
    ∃ η > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, NoFlatOn (A N) (Icc 0 (η*(N:ℝ)^2)) := by
  let ε := (1-δ*M)/(2*(M+1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hδ) (by positivity)
  have hbudget : (δ+ε)*M < 1 := by
    have hεM : ε*M ≤ (1-δ*M)/2 := by
      calc
        _ ≤ ε*(M+1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = _ := by
          dsimp [ε]
          have hp : 0 < M+1 := by positivity
          field_simp [hp.ne']
    linarith only [hδ,hεM]
  obtain ⟨η,hη,N₀,hN₀,hwindow⟩ := sqrt_energy_div_le_on_quadratic_window hB hC hε
  refine ⟨min η η₀,lt_min hη hη₀,N₀,hN₀,?_⟩
  intro N hN
  apply (noFlatOn_iff_not_flat (A N) _).mpr
  intro E hE
  have hη' : E ∈ Icc 0 (η*(N:ℝ)^2) :=
    ⟨hE.1,hE.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))⟩
  have hη₀' : E ∈ Icc 0 (η₀*(N:ℝ)^2) :=
    ⟨hE.1,hE.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))⟩
  obtain ⟨z,D,K,hD,hK,hR⟩ := hcomparison N (hN₀.trans_le hN) E hη₀'
  apply not_flat_of_valueSpace_squareAbsorption (A N) (hA N) a ha (hell N) E z D K hD
  let R := valueSpaceReferenceInverse D (formGraphValue 0)
  have hbound : ‖R*K*R‖ ≤ δ+ε := hR.trans (add_le_add le_rfl (hwindow N hN E hη'))
  exact (mul_le_mul hbound hK (norm_nonneg _) ((norm_nonneg _).trans hbound)).trans_lt hbudget

end PeriodicAcoustic.Class43
