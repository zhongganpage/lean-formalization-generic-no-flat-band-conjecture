import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! A dyadic normal-form recurrence with geometric-prefactor losses
has an explicit exponentially decaying envelope. -/

noncomputable section

namespace PeriodicAcoustic.Class20

/-- The increasing dyadic scale with a summable-width denominator. -/
def dyadicWidthScale (K : ℝ) (j : ℕ) : ℝ :=
  K*(2 : ℝ)^j/((j : ℝ)+4)^2

private theorem linear_power_four_le_dyadic (j : ℕ) :
    ((j : ℝ)+5)^4 ≤ 1296*(2 : ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      norm_num
    · have hjN : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
      have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjN
      let t := (j : ℝ)+5
      have ht : 0 ≤ t-6 := by dsimp [t]; linarith
      have hPoly : (t+1)^4 ≤ 2*t^4 := by
        have he : 2*t^4-(t+1)^4 =
            (t-6)^4+20*(t-6)^3+138*(t-6)^2+356*(t-6)+191 := by ring
        rw [← sub_nonneg,he]
        positivity
      rw [Nat.cast_succ,pow_succ (2 : ℝ) j]
      rw [show (j : ℝ)+1+5 = t+1 by dsimp [t]; ring]
      linarith only [hPoly,ih]

private theorem dyadicWidthScale_margins {K : ℝ} (hK : 0 < K) (j : ℕ) :
    K/1296*((j : ℝ)+1) ≤ dyadicWidthScale K j ∧
      K/1296*((j : ℝ)+1) ≤ 2*dyadicWidthScale K j-dyadicWidthScale K (j+1) := by
  let x : ℝ := j
  have hx : 0 ≤ x := Nat.cast_nonneg j
  let G := dyadicWidthScale K j
  have hG : 0 < G := by dsimp [G,dyadicWidthScale]; positivity
  have hP : (x+5)^4 ≤ 1296*(2 : ℝ)^j := linear_power_four_le_dyadic j
  have h₁ : (K/1296)*(x+5) ≤ G/(x+5) := by
    have h4 : (x+4)^2 ≤ (x+5)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hMul : (x+5)^2*(x+4)^2 ≤ (x+5)^4 := by
      calc
        _ ≤ (x+5)^2*(x+5)^2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = _ := by ring
    have hBound := mul_le_mul_of_nonneg_left (hMul.trans hP) hK.le
    dsimp only [G,dyadicWidthScale]
    change K/1296*(x+5) ≤ (K*(2 : ℝ)^j/(x+4)^2)/(x+5)
    rw [div_div,le_div_iff₀ (by positivity : 0 < (x+4)^2*(x+5))]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0 : ℝ) < 1296)]
    linarith only [hBound]
  have hδ : G/(x+5) ≤ 2*G-dyadicWidthScale K (j+1) := by
    have hFormula : dyadicWidthScale K (j+1) =
        2*G*((x+4)^2/(x+5)^2) := by
      dsimp only [G,dyadicWidthScale,x]
      rw [Nat.cast_succ,pow_succ]
      field_simp
      ring
    rw [hFormula]
    have hX₀ : 0 < x+5 := by positivity
    have hSimple : (x+5) ≤ 2*((x+5)^2-(x+4)^2) := by nlinarith
    have hBound := mul_le_mul_of_nonneg_left hSimple hG.le
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (x+5)^2)
    rw [show G/(x+5)*(x+5)^2 = G*(x+5) by field_simp [hX₀.ne'],
      show (2*G-2*G*((x+4)^2/(x+5)^2))*(x+5)^2 =
        G*(2*((x+5)^2-(x+4)^2)) by field_simp [hX₀.ne']]
    exact hBound
  have hSmall : (K/1296)*(x+1) ≤ (K/1296)*(x+5) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hG' : G/(x+5) ≤ G := div_le_self hG.le (by linarith)
  exact ⟨hSmall.trans (h₁.trans hG'),hSmall.trans (h₁.trans hδ)⟩

/-- A geometric bound on stage constants is absorbed by the dyadic
decay. The small initial factor controls the quadratic recurrence. -/
theorem dyadicNormalFormBootstrap (u P : ℕ → ℝ)
    {K b c ε P₀ s m : ℝ} (hK : 0 < K) (hb : 0 < b) (hc : b < c)
    (hε : 0 ≤ ε) (hP₀ : 0 ≤ P₀)
    (hm₁ : m ≤ (c-b)*(K/1296)) (hm₂ : m ≤ b*(K/1296))
    (hs : s ≤ m) (hSmall : P₀*Real.exp (-m) ≤ 1/2)
    (hεSmall : ε ≤ Real.exp (-b*dyadicWidthScale K 0))
    (hP : ∀ j, 0 ≤ P j ∧ P j ≤ P₀*Real.exp (s*j))
    (hu : ∀ j, 0 ≤ u j) (hInitial : u 0 ≤ ε)
    (hStep : ∀ j, u (j+1) ≤ P j*(Real.exp (-c*dyadicWidthScale K j)*u j+(u j)^2)) :
    ∀ j, u j ≤ ε*Real.exp (-b*(dyadicWidthScale K j-dyadicWidthScale K 0)) := by
  let Φ := dyadicWidthScale K
  let W (j : ℕ) := Real.exp (-b*(Φ j-Φ 0))
  have hTrade (j : ℕ) (t : ℝ) (ht : m*((j : ℝ)+1) ≤ t) :
      P j*Real.exp (-t) ≤ 1/2 := by
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have he : s*(j : ℝ)-t ≤ -m := by
      nlinarith only [mul_le_mul_of_nonneg_right hs hj,ht]
    calc
      _ ≤ (P₀*Real.exp (s*j))*Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (hP j).2 (Real.exp_pos _).le
      _ = P₀*Real.exp (s*j-t) := by rw [mul_assoc,← Real.exp_add]; simp [sub_eq_add_neg]
      _ ≤ P₀*Real.exp (-m) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hP₀
      _ ≤ _ := hSmall
  have hεScale : ε*Real.exp (b*Φ 0) ≤ 1 := by
    have he := mul_le_mul_of_nonneg_right hεSmall (Real.exp_pos (b*Φ 0)).le
    simpa only [Φ,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero] using he
  have hU (j : ℕ) : u j ≤ ε*W j := by
    induction j with
    | zero => simpa only [W,sub_self,mul_zero,Real.exp_zero,mul_one] using hInitial
    | succ j ih =>
      have hj : 0 ≤ (j : ℝ)+1 := by positivity
      obtain ⟨hLin,hQuad⟩ := dyadicWidthScale_margins hK j
      let t₁ := c*Φ j+b*Φ j-b*Φ (j+1)
      let t₂ := b*(2*Φ j-Φ (j+1))
      have ht₂ : m*((j : ℝ)+1) ≤ t₂ :=
        (mul_le_mul_of_nonneg_right hm₂ hj).trans
          (by simpa only [Φ,t₂,mul_assoc] using mul_le_mul_of_nonneg_left hQuad hb.le)
      have ht₁ : m*((j : ℝ)+1) ≤ t₁ := by
        have he := mul_le_mul_of_nonneg_left hLin (sub_nonneg.mpr hc.le)
        have h1 := mul_le_mul_of_nonneg_right hm₁ hj
        have hGap := (mul_nonneg (by positivity : 0 ≤ K/1296) hj).trans hQuad
        dsimp only [t₁,Φ]
        nlinarith only [he,h1,mul_nonneg hb.le hGap]
      have hLine : Real.exp (-c*Φ j)*W j = W (j+1)*Real.exp (-t₁) := by
        dsimp only [W,t₁]
        simp only [← Real.exp_add]
        congr 1
        ring
      have hSquare : (W j)^2 = W (j+1)*Real.exp (b*Φ 0)*Real.exp (-t₂) := by
        dsimp only [W,t₂]
        simp only [pow_two,← Real.exp_add]
        congr 1
        ring
      have hW₀ : 0 ≤ ε*W (j+1) := mul_nonneg hε (Real.exp_pos _).le
      have hFirst : P j*(Real.exp (-c*Φ j)*(ε*W j)) ≤ (ε*W (j+1))/2 := by
        calc
          _ = (ε*P j)*(Real.exp (-c*Φ j)*W j) := by ring
          _ = (ε*W (j+1))*(P j*Real.exp (-t₁)) := by rw [hLine]; ring
          _ ≤ (ε*W (j+1))*(1/2) := mul_le_mul_of_nonneg_left (hTrade j t₁ ht₁) hW₀
          _ = _ := by ring
      have hSecond : P j*(ε*W j)^2 ≤ (ε*W (j+1))/2 := by
        rw [mul_pow,hSquare]
        calc
          _ = ((ε*W (j+1))*(P j*Real.exp (-t₂)))*(ε*Real.exp (b*Φ 0)) := by ring
          _ ≤ ((ε*W (j+1))*(P j*Real.exp (-t₂)))*1 :=
            mul_le_mul_of_nonneg_left hεScale
              (mul_nonneg (mul_nonneg hε (Real.exp_pos _).le) (mul_nonneg (hP j).1 (Real.exp_pos _).le))
          _ ≤ (ε*W (j+1))*(1/2) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (hTrade j t₂ ht₂) hW₀
          _ = _ := by ring
      have hComp := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ih (Real.exp_pos (-c*Φ j)).le)
        (pow_le_pow_left₀ (hu j) ih 2)) (hP j).1
      have hMain := (hStep j).trans hComp
      rw [mul_add] at hMain
      linarith only [hMain,hFirst,hSecond]
  exact hU

end PeriodicAcoustic.Class20
