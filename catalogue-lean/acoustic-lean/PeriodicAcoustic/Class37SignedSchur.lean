import PeriodicAcoustic.ComplexPhysicalPersistence

/-! Eliminate the central weak equation and test the outer equation with
the sign operator. All quantitative estimates use physical value norms. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class37

section WeakBlocks

variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A physical inverse of the central weak form gives its stated gap
estimate irrespective of the topology of the weak test space. -/
theorem centralWeakGap_of_inverse (value : X → H) (tests : Set X) (F : X → X → ℂ)
    (I : H →L[ℂ] H) {γ : ℝ} (hγ : 0 < γ) (hI : ‖I‖ ≤ γ⁻¹)
    (x : X) (hsolve : ∀ f : H, (∀ p ∈ tests, F p x = inner ℂ (value p) f) → value x = I f)
    (f : H) (hF : ∀ p ∈ tests, F p x = inner ℂ (value p) f) :
    γ * ‖value x‖ ≤ ‖f‖ := by
  have hnorm : ‖value x‖ ≤ γ⁻¹ * ‖f‖ := by
    rw [hsolve f hF]
    exact (I.le_opNorm f).trans (mul_le_mul_of_nonneg_right hI (norm_nonneg f))
  rw [inv_mul_eq_div] at hnorm
  simpa only [mul_comm] using (le_div_iff₀ hγ).mp hnorm

/-- Uniform bounds on the three bounded terms give one threshold for the
transverse scaling, independent of the chosen weak kernel or phase. -/
theorem signedSchur_scale_of_norm_bounds (K B C : H →L[ℂ] H)
    {M₀ M₁ M₂ κ R g : ℝ} (hκ : 0 < κ) (hg : 0 < g)
    (h₀ : ‖K‖ ≤ M₀) (h₁ : ‖B‖ ≤ M₁) (h₂ : ‖C‖ ≤ M₂)
    (hR : (M₀+M₁*M₂/κ)/g < R) :
    ‖K‖ + ‖B‖*‖C‖/κ < R*g := by
  have hb : ‖B‖*‖C‖ ≤ M₁*M₂ :=
    mul_le_mul h₁ h₂ (norm_nonneg C) ((norm_nonneg B).trans h₁)
  exact (add_le_add h₀ (div_le_div_of_nonneg_right hb hκ.le)).trans_lt ((div_lt_iff₀ hg).mp hR)

/-- A central gap `γ` and an outer residual gap `κ` exclude a weak kernel
once the central perturbation and the two cross terms satisfy the Schur
threshold. The outer form itself may be unbounded on the value space. -/
theorem weakSchur_values_eq_zero_of_outer_residual
    (valueX : X → H) (valueY : Y → H) (testsX : Set X)
    (F : X → X → ℂ)
    (K B C : H →L[ℂ] H) {γ κ : ℝ} (hκ : 0 < κ)
    (hsmall : ‖K‖ + ‖B‖*‖C‖/κ < γ)
    (x : X) (y : Y)
    (hgap : ∀ f : H, (∀ p ∈ testsX, F p x = inner ℂ (valueX p) f) → γ*‖valueX x‖ ≤ ‖f‖)
    (hcenter : ∀ p ∈ testsX, F p x +
      inner ℂ (valueX p) (K (valueX x) + B (valueY y)) = 0)
    (houterNorm : κ*‖valueY y‖ ≤ ‖C (valueX x)‖) :
    valueX x = 0 ∧ valueY y = 0 := by
  let d := γ - ‖K‖
  let U := ‖valueX x‖
  let V := ‖valueY y‖
  have hprod : ‖B‖*‖C‖ < κ*d := by
    have hquot : ‖B‖*‖C‖/κ < γ - ‖K‖ := by linarith only [hsmall]
    simpa only [d,mul_comm] using (div_lt_iff₀ hκ).mp hquot
  have hd : 0 < d := pos_of_mul_pos_right ((by positivity : 0 ≤ ‖B‖*‖C‖).trans_lt hprod) hκ.le
  have hforced : ∀ p ∈ testsX, F p x =
      inner ℂ (valueX p) (-(K (valueX x) + B (valueY y))) := by
    intro p hp
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_left (hcenter p hp)
  have hcenterNorm : d*U ≤ ‖B‖*V := by
    have h := hgap _ hforced
    rw [norm_neg] at h
    have hr := (norm_add_le (K (valueX x)) (B (valueY y))).trans
      (add_le_add (K.le_opNorm _) (B.le_opNorm _))
    change γ*U ≤ _ at h
    change _ ≤ ‖K‖*U + ‖B‖*V at hr
    dsimp [d]
    linarith only [h.trans hr]
  have houterBound : κ*V ≤ ‖C‖*U := houterNorm.trans (C.le_opNorm _)
  have hy : valueY y = 0 := by
    by_contra hne
    have hV : 0 < V := norm_pos_iff.mpr hne
    have hsum : (κ*d)*V ≤ (‖B‖*‖C‖)*V := calc
      _ = d*(κ*V) := by ring
      _ ≤ d*(‖C‖*U) := mul_le_mul_of_nonneg_left houterBound hd.le
      _ = ‖C‖*(d*U) := by ring
      _ ≤ ‖C‖*(‖B‖*V) := mul_le_mul_of_nonneg_left hcenterNorm (norm_nonneg _)
      _ = _ := by ring
    exact hsum.not_gt (mul_lt_mul_of_pos_right hprod hV)
  have hx : valueX x = 0 := by
    by_contra hne
    have hU : 0 < U := norm_pos_iff.mpr hne
    have hV : V = 0 := by simp [V,hy]
    rw [hV,mul_zero] at hcenterNorm
    exact hcenterNorm.not_gt (mul_pos hd hU)
  exact ⟨hx,hy⟩

/-- One signed value-contractive test gives a bound for physical forcing. -/
theorem weakResidualLower_of_signed_test (value : Y → H) (y t : Y)
    (J : Y → Y → ℂ) (f : H) (κ : ℝ) (htest : ‖value t‖ ≤ ‖value y‖)
    (hsign : κ*‖value y‖^2 ≤ (J t y).im) (hforced : J t y = inner ℂ (value t) f) :
    κ*‖value y‖ ≤ ‖f‖ := by
  by_cases hy : value y = 0
  · simpa only [hy,norm_zero,mul_zero] using norm_nonneg f
  have hnorm := norm_pos_iff.mpr hy
  have hb : κ*‖value y‖^2 ≤ ‖value y‖*‖f‖ := calc
    _ ≤ (J t y).im := hsign
    _ = (inner ℂ (value t) f).im := by rw [hforced]
    _ ≤ |(inner ℂ (value t) f).im| := le_abs_self _
    _ ≤ ‖inner ℂ (value t) f‖ := Complex.abs_im_le_norm _
    _ ≤ ‖value t‖*‖f‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right htest (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hnorm
  nlinarith only [hb]

/-- A central gap and a signed outer test exclude a weak kernel. -/
theorem signedWeakSchur_values_eq_zero
    (valueX : X → H) (valueY : Y → H) (testsX : Set X)
    (F : X → X → ℂ) (J : Y → Y → ℂ)
    (K B C : H →L[ℂ] H) {γ κ : ℝ} (hκ : 0 < κ)
    (hsmall : ‖K‖ + ‖B‖*‖C‖/κ < γ)
    (x : X) (y t : Y)
    (hgap : ∀ f : H, (∀ p ∈ testsX, F p x = inner ℂ (valueX p) f) → γ*‖valueX x‖ ≤ ‖f‖)
    (htest : ‖valueY t‖ ≤ ‖valueY y‖)
    (hsign : κ*‖valueY y‖^2 ≤ (J t y).im)
    (hcenter : ∀ p ∈ testsX, F p x +
      inner ℂ (valueX p) (K (valueX x) + B (valueY y)) = 0)
    (houter : J t y + inner ℂ (valueY t) (C (valueX x)) = 0) :
    valueX x = 0 ∧ valueY y = 0 := by
  have hf : J t y = inner ℂ (valueY t) (-(C (valueX x))) := by
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_left houter
  have h := weakResidualLower_of_signed_test valueY y t J _ κ htest hsign hf
  rw [norm_neg] at h
  exact weakSchur_values_eq_zero_of_outer_residual valueX valueY testsX F K B C
    hκ hsmall x y hgap hcenter h

end WeakBlocks

section WeakPencil

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Central and outer residual bounds give injectivity on the form graph. -/
theorem weakPencil_injective_of_residualSchur
    (T : G →L[ℂ] G) (V : G →L[ℂ] H) (hV : Function.Injective V)
    (P : G →L[ℂ] G) (hP : ∀ u, P (P u) = P u)
    (F J : G → G → ℂ) (K B C : H →L[ℂ] H) {γ κ : ℝ} (hκ : 0 < κ)
    (hsmall : ‖K‖ + ‖B‖*‖C‖/κ < γ)
    (hgap : ∀ x, P x = x → ∀ f : H,
      (∀ p, P p = p → F p x = inner ℂ (V p) f) → γ*‖V x‖ ≤ ‖f‖)
    (hgapOuter : ∀ y, P y = 0 → ∀ f : H,
      (∀ p, P p = 0 → J p y = inner ℂ (V p) f) → κ*‖V y‖ ≤ ‖f‖)
    (hcenter : ∀ p x y, P p = p → P x = x → P y = 0 →
      inner ℂ p (T (x+y)) = F p x + inner ℂ (V p) (K (V x) + B (V y)))
    (houter : ∀ p x y, P p = 0 → P x = x → P y = 0 →
      inner ℂ p (T (x+y)) = J p y + inner ℂ (V p) (C (V x))) :
    Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change T u = 0 at hu
  let x := P u
  let y := u - x
  have hx : P x = x := hP u
  have hy : P y = 0 := by rw [show y = u-x from rfl,map_sub,hx]; exact sub_self _
  have hxy : x+y = u := add_sub_cancel x u
  have hwhole (p : G) : inner ℂ p (T (x+y)) = 0 := by rw [hxy,hu,inner_zero_right]
  have hf (p : G) (hp : P p = 0) : J p y = inner ℂ (V p) (-(C (V x))) := by
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_left ((houter p x y hp hx hy).symm.trans (hwhole p))
  have h := hgapOuter y hy _ hf
  rw [norm_neg] at h
  obtain ⟨hzx,hzy⟩ := weakSchur_values_eq_zero_of_outer_residual V V {p | P p = p} F
    K B C hκ hsmall x y (hgap x hx)
    (fun p hp => (hcenter p x y hp hx hy).symm.trans (hwhole p)) h
  have hx0 : x = 0 := hV (hzx.trans (map_zero V).symm)
  have hy0 : y = 0 := hV (hzy.trans (map_zero V).symm)
  rw [← hxy,hx0,hy0,add_zero]

/-- The signed Schur criterion on a fixed graph follows by converting
the signed test into an outer forced estimate. -/
theorem weakPencil_injective_of_signedSchur
    (T : G →L[ℂ] G) (V : G →L[ℂ] H) (hV : Function.Injective V)
    (P : G →L[ℂ] G) (hP : ∀ u, P (P u) = P u) (S : G → G)
    (F J : G → G → ℂ) (K B C : H →L[ℂ] H) {γ κ : ℝ} (hκ : 0 < κ)
    (hsmall : ‖K‖ + ‖B‖*‖C‖/κ < γ)
    (hgap : ∀ x, P x = x → ∀ f : H,
      (∀ p, P p = p → F p x = inner ℂ (V p) f) → γ*‖V x‖ ≤ ‖f‖)
    (hS : ∀ y, P y = 0 → P (S y) = 0 ∧ ‖V (S y)‖ ≤ ‖V y‖)
    (hsign : ∀ y, P y = 0 → κ*‖V y‖^2 ≤ (J (S y) y).im)
    (hcenter : ∀ p x y, P p = p → P x = x → P y = 0 →
      inner ℂ p (T (x+y)) = F p x + inner ℂ (V p) (K (V x) + B (V y)))
    (houter : ∀ p x y, P p = 0 → P x = x → P y = 0 →
      inner ℂ p (T (x+y)) = J p y + inner ℂ (V p) (C (V x))) :
    Function.Injective T := by
  apply weakPencil_injective_of_residualSchur T V hV P hP F J K B C hκ hsmall hgap _ hcenter houter
  intro y hy f hf
  exact weakResidualLower_of_signed_test V y (S y) J f κ (hS y hy).2 (hsign y hy) (hf _ (hS y hy).1)

end WeakPencil

/-- The physical complex-phase conclusion with the explicit Class 37
transverse scaling. A uniform choice of the five scalar bounds and of
the exterior signed estimate permits the same `R` at every energy. -/
theorem not_flat_of_signedWeakSchur
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (z : Fin 3 → ℂ)
    (P : formGraph 0 →L[ℂ] formGraph 0) (hP : ∀ u, P (P u) = P u)
    (S : formGraph 0 → formGraph 0) (F J : formGraph 0 → formGraph 0 → ℂ)
    (K B C : CellL2 →L[ℂ] CellL2) {R g κ : ℝ} (hκ : 0 < κ)
    (hsmall : ‖K‖ + ‖B‖*‖C‖/κ < R*g)
    (hgap : ∀ x, P x = x → ∀ f : CellL2,
      (∀ p, P p = p → F p x = inner ℂ (formGraphValue 0 p) f) → (R*g)*‖formGraphValue 0 x‖ ≤ ‖f‖)
    (hS : ∀ y, P y = 0 → P (S y) = 0 ∧ ‖formGraphValue 0 (S y)‖ ≤ ‖formGraphValue 0 y‖)
    (hsign : ∀ y, P y = 0 → κ*‖formGraphValue 0 y‖^2 ≤ (J (S y) y).im)
    (hcenter : ∀ p x y, P p = p → P x = x → P y = 0 →
      inner ℂ p (complexFormPencil A hA E z (x+y)) =
        F p x + inner ℂ (formGraphValue 0 p) (K (formGraphValue 0 x) + B (formGraphValue 0 y)))
    (houter : ∀ p x y, P p = 0 → P x = x → P y = 0 →
      inner ℂ p (complexFormPencil A hA E z (x+y)) =
        J p y + inner ℂ (formGraphValue 0 p) (C (formGraphValue 0 x))) :
    ¬ Flat A E := by
  apply not_flat_of_complex_injective A hA a ha hell E z
  have hV : Function.Injective (formGraphValue 0) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply formGraph_zero_of_value_zero 0
    rw [map_sub,huv,sub_self]
  exact weakPencil_injective_of_signedSchur _ _ hV P hP S F J K B C
    hκ hsmall hgap hS hsign hcenter houter

end PeriodicAcoustic.Class37
