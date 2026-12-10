import PeriodicAcoustic.ComplexPencilInvertibility
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.NoncommRing

/-! The conditional crossed Dirichlet-to-Neumann test for a glide. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic

section Seam

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Half-cell blocks and the inverse used in the seam elimination. -/
structure GlideSeam (V : Type*) [AddCommGroup V] [Module ℂ V] where
  U : Module.End ℂ V
  A₀ : Module.End ℂ V
  B : Module.End ℂ V
  Bstar : Module.End ℂ V
  D₁ : Module.End ℂ V
  R : Module.End ℂ V
  involution : U * U = 1
  inverse_left : R * (D₁ + U * D₁ * U) = 1
  inverse_right : (D₁ + U * D₁ * U) * R = 1

namespace GlideSeam

variable (G : GlideSeam V)

def seamBlock : Module.End ℂ V := G.D₁ + G.U * G.D₁ * G.U

theorem inverse_mul_seam : G.R * G.seamBlock = 1 := G.inverse_left

theorem seam_mul_inverse : G.seamBlock * G.R = 1 := G.inverse_right

def leftSelf : Module.End ℂ V := G.A₀ - G.B * G.R * G.Bstar

def crossed : Module.End ℂ V := -(G.B * G.R * G.U * G.Bstar * G.U)

def rightCrossed : Module.End ℂ V := -(G.U * G.B * G.U * G.R * G.Bstar)

def diagonal : Module.End ℂ V := G.leftSelf + G.U * G.leftSelf * G.U

def negativeHermitianCrossed : Module.End ℂ V :=
  -((2 : ℂ)⁻¹ • (G.crossed + G.rightCrossed))

theorem seamBlock_commute : G.seamBlock * G.U = G.U * G.seamBlock := by
  unfold seamBlock
  calc
    _ = G.D₁ * G.U + G.U * G.D₁ * (G.U * G.U) := by noncomm_ring
    _ = (G.U * G.U) * G.D₁ * G.U + G.U * G.D₁ := by rw [G.involution, mul_one, one_mul]
    _ = _ := by noncomm_ring

theorem inverse_commute : G.R * G.U = G.U * G.R := by
  calc
    _ = G.R * G.U * (G.seamBlock * G.R) := by rw [G.seam_mul_inverse, mul_one]
    _ = G.R * (G.U * G.seamBlock) * G.R := by noncomm_ring
    _ = G.R * (G.seamBlock * G.U) * G.R := by rw [G.seamBlock_commute]
    _ = (G.R * G.seamBlock) * G.U * G.R := by noncomm_ring
    _ = _ := by rw [G.inverse_mul_seam, one_mul]

theorem rightCrossed_eq_conjugate : G.rightCrossed = G.U * G.crossed * G.U := by
  unfold rightCrossed crossed
  calc
    _ = -(G.U * G.B * (G.U * G.R) * G.Bstar) := by noncomm_ring
    _ = -(G.U * G.B * (G.R * G.U) * G.Bstar) := by rw [G.inverse_commute]
    _ = -(G.U * G.B * G.R * G.U * G.Bstar * (G.U * G.U)) := by
      rw [G.involution, mul_one]
      noncomm_ring
    _ = _ := by noncomm_ring

theorem negativeHermitianCrossed_commute :
    G.negativeHermitianCrossed * G.U = G.U * G.negativeHermitianCrossed := by
  rw [negativeHermitianCrossed, G.rightCrossed_eq_conjugate, neg_mul, mul_neg,
    smul_mul_assoc, mul_smul_comm]
  congr 2
  calc
    _ = G.crossed * G.U + G.U * G.crossed * (G.U * G.U) := by noncomm_ring
    _ = G.U * G.crossed + (G.U * G.U) * G.crossed * G.U := by
      rw [G.involution, mul_one, one_mul, add_comm]
    _ = _ := by noncomm_ring

private theorem seam_solve (fL fS fR : V)
    (hS : G.Bstar fL + G.seamBlock fS + (G.U * G.Bstar * G.U) fR = 0) :
    fS = -(G.R * G.Bstar) fL - (G.R * G.U * G.Bstar * G.U) fR := by
  have h := congrArg G.R hS
  simp only [map_add, map_zero] at h
  change (G.R * G.Bstar) fL + (G.R * G.seamBlock) fS +
    (G.R * (G.U * G.Bstar * G.U)) fR = 0 at h
  rw [G.inverse_mul_seam, Module.End.one_apply] at h
  simp only [← mul_assoc] at h
  calc
    _ = (-(G.R * G.Bstar) fL - (G.R * G.U * G.Bstar * G.U) fR) +
        ((G.R * G.Bstar) fL + fS + (G.R * G.U * G.Bstar * G.U) fR) := by abel
    _ = _ := by rw [h, add_zero]

/-- Eliminate the single seam trace and identify both exterior fluxes. -/
theorem exterior_fluxes (fL fS fR : V)
    (hS : G.Bstar fL + G.seamBlock fS + (G.U * G.Bstar * G.U) fR = 0) :
    G.A₀ fL + G.B fS = G.leftSelf fL + G.crossed fR ∧
    (G.U * G.B * G.U) fS + (G.U * G.A₀ * G.U) fR =
      G.rightCrossed fL + (G.U * G.leftSelf * G.U) fR := by
  rw [G.seam_solve fL fS fR hS]
  constructor
  · simp only [leftSelf, crossed, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
      Module.End.mul_apply]
    abel
  · have h : (G.U * G.B * G.U) * (G.R * G.U * G.Bstar * G.U) =
        G.U * G.B * G.R * G.Bstar * G.U := by
      calc
        _ = G.U * G.B * (G.U * G.R) * G.U * G.Bstar * G.U := by noncomm_ring
        _ = G.U * G.B * G.R * (G.U * G.U) * G.Bstar * G.U := by
          rw [← G.inverse_commute]
          noncomm_ring
        _ = _ := by rw [G.involution, mul_one]
    simp only [map_sub, map_neg]
    change -((G.U * G.B * G.U) * (G.R * G.Bstar)) fL -
      ((G.U * G.B * G.U) * (G.R * G.U * G.Bstar * G.U)) fR + _ = _
    rw [h]
    have hf : G.U * G.leftSelf * G.U =
        G.U * G.A₀ * G.U - (G.U * G.B * G.R * G.Bstar * G.U) := by
      unfold leftSelf
      noncomm_ring
    rw [hf, rightCrossed, LinearMap.neg_apply, LinearMap.sub_apply]
    rw [← mul_assoc]
    abel

/-- A homogeneous solution with a nonzero multiplier satisfies the exact cap pencil. -/
theorem bloch_cap_pencil {ζ : ℂ} (hζ : ζ ≠ 0) {fL fS fR : V}
    (hS : G.Bstar fL + G.seamBlock fS + (G.U * G.Bstar * G.U) fR = 0)
    (hvalue : fR = ζ • fL)
    (hflux : (G.U * G.B * G.U) fS + (G.U * G.A₀ * G.U) fR +
      ζ • (G.A₀ fL + G.B fS) = 0) :
    G.diagonal fL + ζ • G.crossed fL + ζ⁻¹ • G.rightCrossed fL = 0 := by
  obtain ⟨hL, hR⟩ := G.exterior_fluxes fL fS fR hS
  rw [hR, hL, hvalue, map_smul, map_smul] at hflux
  apply (smul_eq_zero.mp ?_).resolve_left hζ
  calc
    ζ • (G.diagonal fL + ζ • G.crossed fL + ζ⁻¹ • G.rightCrossed fL) =
      G.rightCrossed fL + ζ • (G.U * G.leftSelf * G.U) fL +
        ζ • (G.leftSelf fL + ζ • G.crossed fL) := by
      simp only [diagonal, LinearMap.add_apply, smul_add, smul_smul ζ ζ⁻¹,
        mul_inv_cancel₀ hζ, one_smul]
      abel
    _ = 0 := hflux

end GlideSeam
end Seam

namespace GlideSeam

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (G : GlideSeam V)

theorem involution_symmetric_of_preserves_inner
    (hU : ∀ x y, inner ℂ (G.U x) (G.U y) = inner ℂ x y) : G.U.IsSymmetric := by
  intro x y
  have hUU : G.U (G.U y) = y := DFunLike.congr_fun G.involution y
  simpa only [hUU] using hU x (G.U y)

theorem seamBlock_symmetric (hU : G.U.IsSymmetric) (hD : G.D₁.IsSymmetric) :
    G.seamBlock.IsSymmetric := by
  intro x y
  have hconj : inner ℂ (G.U (G.D₁ (G.U x))) y = inner ℂ x (G.U (G.D₁ (G.U y))) := by
    rw [hU, hD, hU]
  simp only [seamBlock, LinearMap.add_apply, Module.End.mul_apply, inner_add_left, inner_add_right]
  rw [hD x y, hconj]

theorem inverse_symmetric (hM : G.seamBlock.IsSymmetric) : G.R.IsSymmetric := by
  intro x y
  have h := hM (G.R x) (G.R y)
  have hMR (z : V) : G.seamBlock (G.R z) = z := DFunLike.congr_fun G.seam_mul_inverse z
  rw [hMR, hMR] at h
  exact h.symm

theorem crossed_adjoint (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y) (x y : V) :
    inner ℂ x (G.crossed y) = inner ℂ (G.rightCrossed x) y := by
  simp only [crossed, rightCrossed, LinearMap.neg_apply, Module.End.mul_apply,
    inner_neg_left, inner_neg_right]
  congr 1
  have hBstar (x y : V) : inner ℂ x (G.Bstar y) = inner ℂ (G.B x) y := by
    calc
      _ = star (inner ℂ (G.Bstar y) x) := (inner_conj_symm _ _).symm
      _ = star (inner ℂ y (G.B x)) := congrArg star (hB y x).symm
      _ = _ := inner_conj_symm _ _
  rw [hB, ← hR, ← hU, hBstar, ← hU]

private theorem commute_apply {F T : Module.End ℂ V} (h : F * T = T * F) (x : V) :
    F (T x) = T (F x) := DFunLike.congr_fun h x

def evenPart (x : V) : V := (2 : ℂ)⁻¹ • (x + G.U x)

def oddPart (x : V) : V := (2 : ℂ)⁻¹ • (x - G.U x)

theorem part_add (x : V) : G.evenPart x + G.oddPart x = x := by
  unfold evenPart oddPart
  module

private theorem involution_apply (x : V) : G.U (G.U x) = x :=
  DFunLike.congr_fun G.involution x

theorem evenPart_even (x : V) : G.U (G.evenPart x) = G.evenPart x := by
  simp only [evenPart, map_smul, map_add, G.involution_apply]
  rw [add_comm]

theorem oddPart_odd (x : V) : G.U (G.oddPart x) = -G.oddPart x := by
  simp only [oddPart, map_smul, map_sub, G.involution_apply]
  module

private theorem even_odd_orthogonal (hU : G.U.IsSymmetric) {x y : V}
    (hx : G.U x = x) (hy : G.U y = -y) : inner ℂ x y = 0 := by
  have h := hU x y
  rw [hx, hy, inner_neg_right] at h
  linear_combination h / 2

private theorem inner_part_add (F : Module.End ℂ V) (hF : F * G.U = G.U * F)
    (hU : G.U.IsSymmetric) (x : V) :
    inner ℂ x (F x) = inner ℂ (G.evenPart x) (F (G.evenPart x)) +
      inner ℂ (G.oddPart x) (F (G.oddPart x)) := by
  have hFe : G.U (F (G.evenPart x)) = F (G.evenPart x) := by
    rw [← commute_apply hF, G.evenPart_even]
  have hFo : G.U (F (G.oddPart x)) = -F (G.oddPart x) := by
    rw [← commute_apply hF, G.oddPart_odd, map_neg]
  have heo := G.even_odd_orthogonal hU (G.evenPart_even x) hFo
  have hoe : inner ℂ (G.oddPart x) (F (G.evenPart x)) = 0 := by
    rw [← inner_conj_symm, G.even_odd_orthogonal hU hFe (G.oddPart_odd x), map_zero]
  conv_lhs => rw [← G.part_add x]
  simp [map_add, inner_add_left, inner_add_right, heo, hoe]

def crossedForm (x : V) : ℝ := (inner ℂ x (G.negativeHermitianCrossed x)).re

def inverseForm (x : V) : ℝ := (inner ℂ x (G.R x)).re

theorem crossedForm_eq (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y) (x : V) :
    G.crossedForm x = (inner ℂ (G.Bstar x) (G.R (G.U (G.Bstar (G.U x))))).re := by
  have hAdj : (inner ℂ x (G.rightCrossed x)).re = (inner ℂ x (G.crossed x)).re := by
    rw [G.crossed_adjoint hU hR hB, ← RCLike.re_eq_complex_re, inner_re_symm]
  unfold crossedForm negativeHermitianCrossed
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply,
    inner_neg_right, inner_smul_right, inner_add_right]
  rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.neg_re,
    Complex.re_ofReal_mul, Complex.add_re, hAdj]
  simp only [crossed, LinearMap.neg_apply, inner_neg_right, Complex.neg_re,
    Module.End.mul_apply, hB]
  ring

/-- A negative real Bloch multiplier has exactly the claimed Hermitian form. -/
theorem cap_pencil_real_form (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y)
    {ζ : ℝ} (hζ : ζ < 0) (f : V) :
    (inner ℂ f (G.diagonal f + (ζ : ℂ) • G.crossed f +
      (ζ : ℂ)⁻¹ • G.rightCrossed f)).re =
      (inner ℂ f (G.diagonal f)).re + |ζ + ζ⁻¹| * G.crossedForm f := by
  have hAdj : (inner ℂ f (G.rightCrossed f)).re = (inner ℂ f (G.crossed f)).re := by
    rw [G.crossed_adjoint hU hR hB, ← RCLike.re_eq_complex_re, inner_re_symm]
  unfold crossedForm negativeHermitianCrossed
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply,
    inner_neg_right, inner_smul_right, inner_add_right]
  rw [show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv]
  simp only [Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul, hAdj]
  rw [abs_of_neg (add_neg hζ (inv_lt_zero.mpr hζ))]
  ring

private theorem twisted_inverseForm (hU : G.U.IsSymmetric) (x : V) :
    (inner ℂ x (G.R (G.U x))).re =
      G.inverseForm (G.evenPart x) - G.inverseForm (G.oddPart x) := by
  have hc : (G.R * G.U) * G.U = G.U * (G.R * G.U) := by
    rw [← mul_assoc, ← G.inverse_commute]
  have h := congrArg Complex.re (G.inner_part_add (G.R * G.U) hc hU x)
  simpa only [Module.End.mul_apply, G.evenPart_even, G.oddPart_odd, map_neg,
    inner_neg_right, Complex.add_re, Complex.neg_re, inverseForm, sub_eq_add_neg] using h

/-- The even cap block is the difference of its even and odd seam forms. -/
theorem crossedForm_even (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y) {x : V} (hx : G.U x = x) :
    G.crossedForm x = G.inverseForm (G.evenPart (G.Bstar x)) -
      G.inverseForm (G.oddPart (G.Bstar x)) := by
  rw [G.crossedForm_eq hU hR hB, hx, G.twisted_inverseForm hU]

/-- The odd cap block is the difference of its odd and even seam forms. -/
theorem crossedForm_odd (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y) {x : V} (hx : G.U x = -x) :
    G.crossedForm x = G.inverseForm (G.oddPart (G.Bstar x)) -
      G.inverseForm (G.evenPart (G.Bstar x)) := by
  rw [G.crossedForm_eq hU hR hB, hx, map_neg, map_neg, map_neg, inner_neg_right,
    Complex.neg_re, G.twisted_inverseForm hU]
  ring

theorem inverseForm_positive (hM : ∀ x ≠ 0, 0 < (inner ℂ x (G.seamBlock x)).re)
    (x : V) (hx : x ≠ 0) : 0 < G.inverseForm x := by
  have hMR : G.seamBlock (G.R x) = x := DFunLike.congr_fun G.seam_mul_inverse x
  have hRx : G.R x ≠ 0 := by
    intro hz
    apply hx
    simpa [hz] using hMR.symm
  specialize hM _ hRx
  rw [hMR, ← RCLike.re_eq_complex_re, inner_re_symm] at hM
  exact hM

/-- Parity-block dominance and injectivity of the crossed half-cell adjoint
give strict positivity on every nonzero cap trace. -/
theorem crossedForm_positive_of_dominance (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y)
    (hBi : Function.Injective G.Bstar)
    (hM : ∀ x ≠ 0, 0 < (inner ℂ x (G.seamBlock x)).re) {q : ℝ} (hq : q ^ 2 < 1)
    (he : ∀ x, G.U x = x → G.inverseForm (G.oddPart (G.Bstar x)) ≤
      q ^ 2 * G.inverseForm (G.evenPart (G.Bstar x)))
    (ho : ∀ x, G.U x = -x → G.inverseForm (G.evenPart (G.Bstar x)) ≤
      q ^ 2 * G.inverseForm (G.oddPart (G.Bstar x))) (x : V) (hx : x ≠ 0) :
    0 < G.crossedForm x := by
  have hstrict {z same other : V} (hz : z ≠ 0) (hs : same + other = G.Bstar z)
      (hd : G.inverseForm other ≤ q ^ 2 * G.inverseForm same) :
      0 < G.inverseForm same - G.inverseForm other := by
    have hsame : same ≠ 0 := by
      intro hzsame
      have hd0 : G.inverseForm other ≤ 0 := by simpa [hzsame, inverseForm] using hd
      have hother : other = 0 := by
        by_contra hne
        exact (not_lt_of_ge hd0) (G.inverseForm_positive hM _ hne)
      apply hz
      apply hBi
      simpa [hzsame, hother] using hs.symm
    have hsamepos := G.inverseForm_positive hM _ hsame
    have hbound := mul_lt_mul_of_pos_right hq hsamepos
    linarith
  have hepos (y : V) (hy : G.U y = y) (hn : y ≠ 0) : 0 < G.crossedForm y := by
    rw [G.crossedForm_even hU hR hB hy]
    exact hstrict hn (G.part_add _) (he _ hy)
  have hopos (y : V) (hy : G.U y = -y) (hn : y ≠ 0) : 0 < G.crossedForm y := by
    rw [G.crossedForm_odd hU hR hB hy]
    exact hstrict hn (by rw [add_comm, G.part_add]) (ho _ hy)
  have hsplit : G.crossedForm x = G.crossedForm (G.evenPart x) + G.crossedForm (G.oddPart x) := by
    unfold crossedForm
    rw [G.inner_part_add _ G.negativeHermitianCrossed_commute hU, Complex.add_re]
  rw [hsplit]
  by_cases hn : G.evenPart x = 0
  · have hodd : G.oddPart x = x := by simpa [hn] using G.part_add x
    simpa [hn, crossedForm] using hopos _ (G.oddPart_odd x) (by rwa [hodd])
  · by_cases hm : G.oddPart x = 0
    · simpa [hm, crossedForm] using hepos _ (G.evenPart_even x) hn
    · exact add_pos (hepos _ (G.evenPart_even x) hn) (hopos _ (G.oddPart_odd x) hm)

end GlideSeam

section Positivity

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Compactness upgrades a strictly positive continuous crossed form into a
uniform lower bound for sufficiently large scales in a Gårding form. -/
theorem glide_uniform_positive_of_compact (J : X →L[ℂ] H)
    (hJ : IsCompactOperator J) (d : X → ℝ) (w : H → ℝ)
    (hw : Continuous w) (hwpos : ∀ f ≠ 0, 0 < w f) (hwzero : w 0 = 0)
    (hdsmul : ∀ (t : ℂ) (f : X), d (t • f) = ‖t‖ ^ 2 * d f)
    (hwsmul : ∀ (t : ℂ) (f : H), w (t • f) = ‖t‖ ^ 2 * w f)
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hGard : ∀ f, a * ‖f‖ ^ 2 ≤ d f + b * ‖J f‖ ^ 2) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ f, ‖J f‖ ^ 2 ≤ d f + s * w (J f) := by
  let R := Real.sqrt ((1 + |b|) / a)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = (1 + |b|) / a :=
    Real.sq_sqrt (div_nonneg (by positivity) ha.le)
  obtain ⟨K, hK, hJK⟩ := hJ.image_closedBall_subset_compact R
  have hK' : IsCompact (K ∩ Metric.sphere (0 : H) 1) :=
    hK.inter_right Metric.isClosed_sphere
  obtain ⟨s₀, hs₀, hlarge⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧
      ∀ s ≥ s₀, ∀ y ∈ K ∩ Metric.sphere (0 : H) 1, 1 + |b| ≤ s * w y := by
    by_cases hne : (K ∩ Metric.sphere (0 : H) 1).Nonempty
    · obtain ⟨y, hy, hymin⟩ := hK'.exists_isMinOn hne hw.continuousOn
      have hy0 : y ≠ 0 := by
        intro he
        have h := hy.2
        rw [he] at h
        simp at h
      have hpos := hwpos y hy0
      refine ⟨(1 + |b|) / w y, by positivity, ?_⟩
      intro s hs z hz
      calc
        _ ≤ s * w y := (div_le_iff₀ hpos).mp hs
        _ ≤ s * w z := mul_le_mul_of_nonneg_left (hymin hz)
          ((div_nonneg (by positivity) hpos.le).trans hs)
    · exact ⟨0, le_rfl, fun _ _ _ hy => (hne ⟨_, hy⟩).elim⟩
  refine ⟨s₀, fun s hs f => ?_⟩
  have hs0 : 0 ≤ s := hs₀.trans hs
  by_cases hf : J f = 0
  · have h := hGard f
    rw [hf, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    rw [hf, hwzero]
    simpa using (mul_nonneg ha.le (sq_nonneg ‖f‖)).trans h
  let t : ℂ := (‖J f‖ : ℂ)⁻¹
  let u := t • f
  have ht : ‖t‖ = ‖J f‖⁻¹ := by simp [t]
  have hunit : ‖J u‖ = 1 := by
    rw [show J u = t • J f by simp [u], norm_smul, ht,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  suffices h : 1 ≤ d u + s * w (J u) by
    rw [show d u = ‖t‖ ^ 2 * d f from hdsmul _ _,
      show w (J u) = ‖t‖ ^ 2 * w (J f) by simpa [u] using hwsmul t (J f), ht] at h
    have he : ‖J f‖⁻¹ ^ 2 * d f + s * (‖J f‖⁻¹ ^ 2 * w (J f)) =
        (‖J f‖ ^ 2)⁻¹ * (d f + s * w (J f)) := by
      rw [inv_pow]
      ring
    rw [he] at h
    simpa using (le_inv_mul_iff₀ (by positivity : 0 < ‖J f‖ ^ 2)).mp h
  by_contra! hbad
  have hu0 : J u ≠ 0 := by
    intro he
    rw [he, norm_zero] at hunit
    norm_num at hunit
  have hcross := mul_nonneg hs0 (hwpos _ hu0).le
  have hg := hGard u
  rw [hunit, one_pow, mul_one] at hg
  have hbound : ‖u‖ ^ 2 ≤ R ^ 2 := by
    rw [hR2, le_div_iff₀ ha]
    linarith [le_abs_self b]
  have huR : ‖u‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR).mp hbound
  have hKu : J u ∈ K ∩ Metric.sphere (0 : H) 1 :=
    ⟨hJK ⟨u, by simpa [Metric.mem_closedBall] using huR, rfl⟩,
      by simpa [Metric.mem_sphere] using hunit⟩
  have hW := hlarge s hs (J u) hKu
  linarith [mul_nonneg ha.le (sq_nonneg ‖u‖), le_abs_self b]

end Positivity

section Fiber

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Every finite Hermitian scale in the test comes from a negative multiplier. -/
theorem glide_exists_negative_multiplier {s : ℝ} (hs : 2 ≤ s) :
    ∃ ζ : ℝ, ζ < 0 ∧ |ζ + ζ⁻¹| = s := by
  let r := Real.sqrt (s ^ 2 - 4)
  let t := (s + r) / 2
  have hr : r ^ 2 = s ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have htp : 0 < t := by dsimp [t, r]; linarith [Real.sqrt_nonneg (s ^ 2 - 4)]
  have hquad : t ^ 2 - s * t + 1 = 0 := by dsimp only [t]; nlinarith
  refine ⟨-t, neg_neg_of_pos htp, ?_⟩
  rw [inv_neg, ← neg_add, abs_neg, abs_of_pos (add_pos htp (inv_pos.mpr htp))]
  apply (mul_left_inj' htp.ne').mp
  rw [add_mul, inv_mul_cancel₀ htp.ne']
  nlinarith

namespace GlideSeam

variable (G : GlideSeam V)

/-- Analytic realization of the glide seam data at the fixed physical energy.
The nonzero left cap trace records uniqueness of the Dirichlet and seam solves. -/
def RealizesComplexFibers (A : Field) (hA : BoundedField A) (E : ℝ) (j : Fin 3) : Prop :=
  ∀ k : ℂ, ComplexPresent A hA E (Pi.single j k) →
    ∃ fL fS fR : V, fL ≠ 0 ∧
      G.Bstar fL + G.seamBlock fS + (G.U * G.Bstar * G.U) fR = 0 ∧
      fR = Complex.exp (Complex.I * k) • fL ∧
      (G.U * G.B * G.U) fS + (G.U * G.A₀ * G.U) fR +
        Complex.exp (Complex.I * k) • (G.A₀ fL + G.B fS) = 0

/-- Positivity at one finite scale gives a genuinely omitted complex fiber. -/
theorem not_complexPresent_of_finite_glide_scale (A : Field) (hA : BoundedField A) (E : ℝ)
    (j : Fin 3) (hRealize : G.RealizesComplexFibers A hA E j)
    (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y)
    {s : ℝ} (hs : 2 ≤ s)
    (hpos : ∀ f ≠ 0, 0 < (inner ℂ f (G.diagonal f)).re + s * G.crossedForm f) :
    ∃ k : ℂ, (Complex.exp (Complex.I * k)).im = 0 ∧
      (Complex.exp (Complex.I * k)).re < 0 ∧ ¬ ComplexPresent A hA E (Pi.single j k) := by
  obtain ⟨ζ, hζ, hscale⟩ := glide_exists_negative_multiplier hs
  have hζC : (ζ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hζ.ne
  let k := Complex.I⁻¹ * Complex.log (ζ : ℂ)
  have he : Complex.exp (Complex.I * k) = (ζ : ℂ) := by
    rw [show Complex.I * k = Complex.log (ζ : ℂ) by
      dsimp [k]
      rw [← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul], Complex.exp_log hζC]
  refine ⟨k, by simp [he], by simpa [he] using hζ, fun hf => ?_⟩
  obtain ⟨fL, fS, fR, hn, hS, hv, hflux⟩ := hRealize k hf
  rw [he] at hv hflux
  have hp := G.bloch_cap_pencil hζC hS hv hflux
  have hreal := G.cap_pencil_real_form hU hR hB hζ fL
  rw [hp, inner_zero_right, Complex.zero_re, hscale] at hreal
  exact (hpos _ hn).ne' hreal.symm

/-- The finite-scale criterion excludes a flat band of the actual acoustic fiber. -/
theorem not_flat_of_finite_glide_scale (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic A a) (E : ℝ) (j : Fin 3)
    (hRealize : G.RealizesComplexFibers A hA E j) (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y)
    {s : ℝ} (hs : 2 ≤ s)
    (hpos : ∀ f ≠ 0, 0 < (inner ℂ f (G.diagonal f)).re + s * G.crossedForm f) :
    ¬ Flat A E := by
  obtain ⟨k, _, _, homit⟩ := G.not_complexPresent_of_finite_glide_scale A hA E j hRealize hU hR hB hs hpos
  exact fun hf => homit ((flat_iff_complex_persistence A hA a ha hEll E).mp hf _)

/-- The omitted complex fiber is invertible in the graph realization. -/
theorem exists_invertible_negative_glide_fiber (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hEll : RealElliptic A a) (E : ℝ) (j : Fin 3)
    (hRealize : G.RealizesComplexFibers A hA E j) (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y)
    {s : ℝ} (hs : 2 ≤ s)
    (hpos : ∀ f ≠ 0, 0 < (inner ℂ f (G.diagonal f)).re + s * G.crossedForm f) :
    ∃ k : ℂ, (Complex.exp (Complex.I * k)).im = 0 ∧
      (Complex.exp (Complex.I * k)).re < 0 ∧ IsUnit (complexFormPencil A hA E (Pi.single j k)) := by
  obtain ⟨k, him, hre, homit⟩ := G.not_complexPresent_of_finite_glide_scale A hA E j hRealize hU hR hB hs hpos
  exact ⟨k, him, hre, (isUnit_complexFormPencil_iff_omitted A hA ha hEll E _).mpr homit⟩

/-- A compact trace realization of the two forms produces an admissible
finite scale and hence excludes a flat band. Here `i` sends the cap core to
the positive-order form domain and `J` sends that domain to its weaker trace space. -/
theorem not_flat_of_compact_glide_trace
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hEll : RealElliptic A a)
    (E : ℝ) (j : Fin 3) (hRealize : G.RealizesComplexFibers A hA E j)
    (hU : G.U.IsSymmetric) (hR : G.R.IsSymmetric)
    (hB : ∀ x y, inner ℂ x (G.B y) = inner ℂ (G.Bstar x) y)
    (i : V →ₗ[ℂ] X) (J : X →L[ℂ] H) (hJi : Function.Injective (J ∘ i))
    (hJ : IsCompactOperator J) (d : X → ℝ) (w : H → ℝ)
    (hd : ∀ f, d (i f) = (inner ℂ f (G.diagonal f)).re)
    (hwG : ∀ f, w (J (i f)) = G.crossedForm f)
    (hw : Continuous w) (hwpos : ∀ f ≠ 0, 0 < w f) (hwzero : w 0 = 0)
    (hdsmul : ∀ (t : ℂ) (f : X), d (t • f) = ‖t‖ ^ 2 * d f)
    (hwsmul : ∀ (t : ℂ) (f : H), w (t • f) = ‖t‖ ^ 2 * w f)
    {c : ℝ} (hc : 0 < c) (b : ℝ)
    (hGard : ∀ f, c * ‖f‖ ^ 2 ≤ d f + b * ‖J f‖ ^ 2) :
    ¬ Flat A E := by
  obtain ⟨s₀, hs₀⟩ := glide_uniform_positive_of_compact J hJ d w hw hwpos hwzero hdsmul hwsmul hc b hGard
  apply G.not_flat_of_finite_glide_scale A hA a ha hEll E j hRealize hU hR hB (s := max 2 s₀) (le_max_left _ _)
  intro f hf
  have hne : J (i f) ≠ 0 := by
    intro hz
    exact hf (hJi (by simpa [Function.comp_def] using hz))
  have hb := hs₀ (max 2 s₀) (le_max_right _ _) (i f)
  rw [hd, hwG] at hb
  exact (pow_pos (norm_pos_iff.mpr hne) 2).trans_le hb

end GlideSeam

end Fiber

end PeriodicAcoustic

