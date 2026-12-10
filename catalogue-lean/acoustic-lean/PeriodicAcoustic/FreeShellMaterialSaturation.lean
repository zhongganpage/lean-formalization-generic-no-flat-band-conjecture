import PeriodicAcoustic.FreeShellExactSupport
import Mathlib.Analysis.Matrix.Order

/-! A saturated material inequality puts the shifted gradient in the
pointwise eigenspace of the matrix field. Gradients attaining different
material values are pointwise orthogonal. -/

noncomputable section

open Filter MeasureTheory Matrix UnitAddTorus
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem pairing_integrable_material {A : Field} (hA : BoundedField A)
    (u : Fin 3 → CellL2) :
    Integrable (fun x => pairing A x (fun i => u i x) (fun j => u j x)) := by
  obtain ⟨b,hb⟩ := hA.bound
  apply integrable_finsetSum _
  intro i _
  apply integrable_finsetSum _
  intro j _
  apply (L2.integrable_inner (𝕜 := ℂ) (u i) (u j)).bdd_mul
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)
  · simpa using hb i j

/-- Equality in the pointwise real-material floor holds exactly when
the complex vector belongs to the corresponding matrix eigenspace. -/
theorem pairing_floor_eq_iff_material {A : Field} {a : ℝ}
    (hsym : ∀ x i j, A x i j = A x j i) (hell : RealElliptic A a)
    (x : Cell) (z : Fin 3 → ℂ) :
    (pairing A x z z).re = a * (∑ i, ‖z i‖ ^ 2) ↔
      ∀ i, (∑ j, (A x i j : ℂ) * z j) = (a : ℂ) * z i := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := A x
  let B : Matrix (Fin 3) (Fin 3) ℝ := M - a • 1
  have hBmul (r : Fin 3 → ℝ) : B *ᵥ r = M *ᵥ r - a • r := by
    change (M - a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ r = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hq (r : Fin 3 → ℝ) :
      star r ⬝ᵥ (B *ᵥ r) = (∑ i, ∑ j, A x i j * (r i * r j)) - a * ∑ i, r i ^ 2 := by
    rw [show star r = r from by ext i; rfl, hBmul, dotProduct_sub, dotProduct_smul]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, M]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp only [dotProduct, smul_eq_mul, pow_two]
  have hB : B.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by
      unfold Matrix.IsHermitian
      apply Matrix.ext
      intro i j
      change A x j i - a * (if j = i then 1 else 0) = A x i j - a * (if i = j then 1 else 0)
      by_cases h : i = j
      · subst j
        rfl
      · simp [h, Ne.symm h, hsym x j i],
      fun r => hq r ▸ sub_nonneg.mpr (hell x r)⟩
  let r (i : Fin 3) := (z i).re
  let s (i : Fin 3) := (z i).im
  have hsplit :
      (pairing A x z z).re - a * (∑ i, ‖z i‖ ^ 2) =
        (star r ⬝ᵥ (B *ᵥ r)) + (star s ⬝ᵥ (B *ᵥ s)) := by
    have hnorm (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have hinner (c : ℝ) (v w : ℂ) :
        ((c : ℂ) * inner ℂ v w).re = c * (v.re * w.re + v.im * w.im) := by
      simp [RCLike.inner_apply, Complex.mul_re, mul_comm]
    rw [hq r,hq s]
    simp only [pairing, Complex.re_sum, hinner, hnorm, mul_add, Finset.sum_add_distrib, r, s]
    ring
  have hrow (v : Fin 3 → ℝ) :
      star v ⬝ᵥ (B *ᵥ v) = 0 ↔ ∀ i, (∑ j, A x i j * v j) = a * v i := by
    rw [hB.dotProduct_mulVec_zero_iff, hBmul, sub_eq_zero]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  constructor
  · intro hz
    have h := sub_eq_zero.mpr hz
    rw [hsplit] at h
    have hreal := (hrow r).mp (by linarith only [h,hB.dotProduct_mulVec_nonneg r,hB.dotProduct_mulVec_nonneg s])
    have himag := (hrow s).mp (by linarith only [h,hB.dotProduct_mulVec_nonneg r,hB.dotProduct_mulVec_nonneg s])
    intro i
    apply Complex.ext
    · simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, r] using hreal i
    · simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, s] using himag i
  · intro hz
    have hreal := (hrow r).mpr fun i => by
      simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, r] using congrArg Complex.re (hz i)
    have himag := (hrow s).mpr fun i => by
      simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, s] using congrArg Complex.im (hz i)
    exact sub_eq_zero.mp (by rw [hsplit,hreal,himag,add_zero])

/-- Equality in the integrated lower material estimate holds exactly when
the shifted gradient lies in the associated pointwise eigenspace a.e. -/
theorem weakForm_floor_eq_iff_ae_material_gradient {A : Field} {a : ℝ}
    (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i) (hell : RealElliptic A a)
    {k : Phase} (u : FormVector k) :
    (weakForm A u u).re = a * kinetic k (mFourierCoeff u.val) ↔
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, (A x i j : ℂ) * u.grad j x) = (a : ℂ) * u.grad i x := by
  let p (x : Cell) : ℂ := pairing A x (fun i => u.grad i x) (fun j => u.grad j x)
  let g (x : Cell) := (p x).re - a * ∑ i, ‖u.grad i x‖^2
  have hp : Integrable p := pairing_integrable_material hA u.grad
  have hint (i : Fin 3) : Integrable (fun x => ‖u.grad i x‖ ^ 2) :=
    (Lp.memLp (u.grad i)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hg : Integrable g := hp.re.sub ((integrable_finsetSum _ (fun i _ => hint i)).const_mul a)
  have hgn (x : Cell) : 0 ≤ g x := sub_nonneg.mpr (pairing_floor hell x _)
  have hI : ∫ x, g x = (weakForm A u u).re - a * kinetic k (mFourierCoeff u.val) := by
    have hpre : Integrable (fun x => (p x).re) := hp.re
    have hmass : Integrable (fun x : Cell => a * ∑ i : Fin 3, ‖u.grad i x‖^2) :=
      (integrable_finsetSum _ (fun i _ => hint i)).const_mul a
    rw [show g = _ from rfl, integral_sub hpre hmass,
      integral_const_mul, integral_finsetSum _ (fun i _ => hint i), kinetic,
      (gradient_parseval k u.val u.grad u.grad_coeff).tsum_eq]
    exact congrArg (· - a * ∑ j, ∫ x, ‖u.grad j x‖ ^ 2) (integral_re hp)
  rw [← sub_eq_zero, ← hI, integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hgn) hg]
  constructor
  · intro h
    filter_upwards [h] with x hx
    exact (pairing_floor_eq_iff_material hsym hell x _).mp (sub_eq_zero.mp hx)
  · intro h
    filter_upwards [h] with x hx
    exact sub_eq_zero.mpr ((pairing_floor_eq_iff_material hsym hell x _).mpr hx)

/-- The upper material equality has the same pointwise interpretation. -/
theorem weakForm_ceiling_eq_iff_ae_material_gradient {A : Field} {b : ℝ}
    (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (hupper : ∀ x (z : Phase), (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    {k : Phase} (u : FormVector k) :
    (weakForm A u u).re = b * kinetic k (mFourierCoeff u.val) ↔
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, (A x i j : ℂ) * u.grad j x) = (b : ℂ) * u.grad i x := by
  have hnegA : BoundedField (-A) := by
    obtain ⟨C,hC⟩ := hA.bound
    exact ⟨fun i j => (hA.measurable i j).neg, ⟨C,fun i j => (hC i j).mono
      fun x hx => by simpa only [Pi.neg_apply, abs_neg] using hx⟩⟩
  have hsymNeg : ∀ x i j, (-A) x i j = (-A) x j i := fun x i j => congrArg Neg.neg (hsym x i j)
  have hneg : RealElliptic (-A) (-b) := by
    intro x v
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      using neg_le_neg (hupper x v)
  have hform : weakForm (-A) u u = -weakForm A u u := by
    simp only [weakForm, pairing, Pi.neg_apply, Complex.ofReal_neg, neg_mul,
      Finset.sum_neg_distrib, integral_neg]
  simpa only [hform, Complex.neg_re, neg_mul, neg_inj, Pi.neg_apply,
    Complex.ofReal_neg, Finset.sum_neg_distrib] using
      (weakForm_floor_eq_iff_ae_material_gradient hnegA hsymNeg hneg u)

/-- The bilinear dot product of two material eigenvectors vanishes when
their real material values differ. -/
theorem material_eigenvectors_bilinear_orthogonal {A : Field}
    (hsym : ∀ x i j, A x i j = A x j i) (x : Cell) {a b : ℝ} (hab : a ≠ b)
    (u v : Fin 3 → ℂ)
    (hu : ∀ i, (∑ j, (A x i j : ℂ) * u j) = (a : ℂ) * u i)
    (hv : ∀ i, (∑ j, (A x i j : ℂ) * v j) = (b : ℂ) * v i) :
    ∑ i, u i * v i = 0 := by
  have hprod : (a : ℂ) * (∑ i, u i * v i) = (b : ℂ) * (∑ i, u i * v i) := by
    calc
      _ = ∑ i, (∑ j, (A x i j : ℂ) * u j) * v i := by
        simp only [hu, Finset.mul_sum, mul_assoc]
      _ = ∑ i, u i * (∑ j, (A x i j : ℂ) * v j) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hsym x j i]
        ring
      _ = _ := by
        simp only [hv, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hz : ((a : ℂ) - (b : ℂ)) * (∑ i, u i * v i) = 0 := by
    rw [sub_mul,hprod,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hab))

/-- Two gradients attaining different material values are pointwise
bilinearly orthogonal a.e., including at different real phases. -/
theorem ae_material_gradients_bilinear_orthogonal {A : Field}
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (hab : a ≠ b)
    {k l : Phase} (u : FormVector k) (v : FormVector l)
    (hu : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ j, (A x i j : ℂ) * u.grad j x) = (a : ℂ) * u.grad i x)
    (hv : ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
      (∑ j, (A x i j : ℂ) * v.grad j x) = (b : ℂ) * v.grad i x) :
    ∀ᵐ x ∂(volume : Measure Cell), ∑ i, u.grad i x * v.grad i x = 0 := by
  filter_upwards [hu,hv] with x hxu hxv
  exact material_eigenvectors_bilinear_orthogonal hsym x hab _ _ hxu hxv

/-- At either open comparison interval's endpoints, presence forces a
nonzero exact-shell vector whose shifted gradient lies in the associated
pointwise material eigenspace. -/
theorem saturation_between_free_shells_material_eigenvector (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (k : Phase) (S : Finset Index) (v w : ℝ)
    (hupperModes : ∀ n ∈ S, modeWeight k n ≤ v)
    (hlowerModes : ∀ n ∉ S, w ≤ modeWeight k n)
    {E : ℝ} (hEl : b*v ≤ E) (hEr : E ≤ a*w)
    (hp : Present A k E) :
    (E < a*w → E = b*v ∧ ∃ u : FormVector k, u.val ≠ 0 ∧
      (∀ n, mFourierCoeff u.val n ≠ 0 → n ∈ S ∧ modeWeight k n = v) ∧
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, (A x i j : ℂ) * u.grad j x) = (b : ℂ) * u.grad i x) ∧
    (b*v < E → E = a*w ∧ ∃ u : FormVector k, u.val ≠ 0 ∧
      (∀ n, mFourierCoeff u.val n ≠ 0 → n ∉ S ∧ modeWeight k n = w) ∧
      ∀ᵐ x ∂(volume : Measure Cell), ∀ i,
        (∑ j, (A x i j : ℂ) * u.grad j x) = (a : ℂ) * u.grad i x) := by
  have h := saturation_between_free_shells_exact_support A hA hsym ha hb hell hupper k S v w
    hupperModes hlowerModes hEl hEr hp
  constructor
  · intro hlt
    obtain ⟨hE,u,hu,hs,_,hm⟩ := h.1 hlt
    exact ⟨hE,u,hu,hs,(weakForm_ceiling_eq_iff_ae_material_gradient hA hsym hupper u).mp hm⟩
  · intro hlt
    obtain ⟨hE,u,hu,hs,_,hm⟩ := h.2 hlt
    exact ⟨hE,u,hu,hs,(weakForm_floor_eq_iff_ae_material_gradient hA hsym hell u).mp hm⟩

end PeriodicAcoustic
