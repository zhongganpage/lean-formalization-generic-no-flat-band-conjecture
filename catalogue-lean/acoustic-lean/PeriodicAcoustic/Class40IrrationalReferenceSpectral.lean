import PeriodicAcoustic.Class43FibreSpectralTail
import PeriodicAcoustic.CoerciveInverse

/-! An omitted real energy window controls the ordinary-mass inverse of
a symmetric weak form with compact embedding. -/

noncomputable section

open Set
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class43

/-- A uniform weak kernel exclusion throughout a real window gives an
inverse at its center with the reciprocal-radius physical norm bound. -/
theorem exists_weakInverse_of_symmetric_shift_gap
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : H →L[ℂ] H) (V : H →L[ℂ] K)
    (hPc : ∀ u v, inner ℂ (P u) v = inner ℂ u (P v)) (hVc : IsCompactOperator V)
    {d B g : ℝ} (hd : 0 < d) (hg : 0 < g)
    (hRe : ∀ u, d*‖u‖^2 ≤ (inner ℂ u (P u)).re + B*‖V u‖^2)
    (hgap : ∀ t ∈ Icc (-g) g, ∀ u : H,
      (∀ v : H, inner ℂ v (P u) = (t : ℂ) * inner ℂ (V v) (V u)) → u = 0) :
    ∃ S : K →L[ℂ] H, (∀ f v, inner ℂ v (P (S f)) = inner ℂ (V v) f) ∧
      ‖V.comp S‖ ≤ g⁻¹ ∧
      ∀ f u, (∀ v, inner ℂ v (P u) = inner ℂ (V v) f) → u = S f := by
  let M := V.adjoint.comp V
  let P₀ := P + (B : ℂ) • M
  have hM (v u : H) : inner ℂ v (M u) = inner ℂ (V v) (V u) :=
    V.adjoint_inner_right v (V u)
  have hP₀ (v u : H) : inner ℂ v (P₀ u) =
      inner ℂ v (P u) + (B : ℂ) * inner ℂ (V v) (V u) := by
    simp only [P₀,add_apply,smul_apply,inner_add_right,
      inner_smul_right,hM]
  have hco : ComplexCoercive P₀ d := by
    intro u
    have hself : (inner ℂ (V u) (V u)).re = ‖V u‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (V u)).symm
    rw [hP₀,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      hself]
    exact hRe u
  let Q := hco.equiv hd
  let J := Q.symm.toContinuousLinearMap.comp V.adjoint
  let R := V.comp J
  have hJ (f : K) : P₀ (J f) = V.adjoint f := Q.apply_symm_apply _
  have hJweak (f : K) (v : H) : inner ℂ v (P₀ (J f)) = inner ℂ (V v) f := by
    rw [hJ,V.adjoint_inner_right]
  have hRcomp : IsCompactOperator R := hVc.comp_clm J
  have hRs : IsSelfAdjoint R := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro x y
    change inner ℂ (R x) y = inner ℂ x (R y)
    have hPs := hPc (J x) (J y)
    have he : conj (inner ℂ (J y) (P₀ (J x))) = inner ℂ (J x) (P₀ (J y)) := by
      rw [hP₀,hP₀,map_add,map_mul,Complex.conj_ofReal,inner_conj_symm,inner_conj_symm,hPs]
    rw [hJweak,hJweak,inner_conj_symm] at he
    exact he.symm
  have hlabel {r : ℝ} (hr : r ∈ spectrum ℝ R) (hr₀ : r ≠ 0) : g ≤ |r⁻¹ - 1 - (B-1)| := by
    have hrzero : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀
    obtain ⟨v,hv,hv₀⟩ := exists_real_label_eigenvector R hRcomp hr hr₀
    let δ := r⁻¹-B
    by_contra! hbad
    have hδ : δ ∈ Icc (-g) g := by
      apply (abs_le.mp ?_)
      have h : r⁻¹-1-(B-1) = δ := by dsimp [δ]; ring
      rw [h] at hbad
      exact hbad.le
    have hu : J v = 0 := hgap δ hδ (J v) (fun w => by
      have h := hJweak v w
      rw [hP₀] at h
      have hval : V (J v) = (r : ℂ) • v := hv
      have hcoeff : (δ : ℂ)*(r : ℂ) = 1-(B : ℂ)*(r : ℂ) := by
        simp only [δ,Complex.ofReal_sub,Complex.ofReal_inv]
        rw [sub_mul,inv_mul_cancel₀ hrzero]
      rw [hval,inner_smul_right,← mul_assoc,hcoeff]
      rw [hval,inner_smul_right] at h
      linear_combination h)
    have hz : (r : ℂ) • v = 0 := by
      change V (J v) = _ at hv
      rw [hu,map_zero] at hv
      exact hv.symm
    exact hv₀ ((smul_eq_zero.mp hz).resolve_left hrzero)
  obtain ⟨T,hT,hleft,_⟩ := exists_bounded_centerInverse R hRs (B-1) g hg @hlabel
  have hB : B-1+1 = B := by ring
  rw [hB] at hleft
  let S := J.comp (1 + (B : ℂ) • T)
  have hleft_apply (f : K) : T f - (B : ℂ) • R (T f) = R f :=
    congrArg (fun A : K →L[ℂ] K => A f) hleft
  have hS (f : K) : V (S f) = T f := by
    change R (f + (B : ℂ) • T f) = T f
    rw [map_add,map_smul]
    exact (sub_eq_iff_eq_add.mp (hleft_apply f)).symm
  have hSweak (f : K) (v : H) : inner ℂ v (P (S f)) = inner ℂ (V v) f := by
    have h := hJweak (f + (B : ℂ) • T f) v
    change inner ℂ v (P₀ (S f)) = _ at h
    rw [hP₀,hS,inner_add_right,inner_smul_right] at h
    exact add_right_cancel h
  have hSt : V.comp S = T := ContinuousLinearMap.ext hS
  refine ⟨S,hSweak,hSt ▸ hT,fun f u hu => ?_⟩
  have hz (v : H) : inner ℂ v (P (u-S f)) = ((0 : ℝ) : ℂ)*inner ℂ (V v) (V (u-S f)) := by
    rw [map_sub,inner_sub_right,hu,hSweak,sub_self,Complex.ofReal_zero,zero_mul]
  exact sub_eq_zero.mp (hgap 0 ⟨by linarith only [hg],hg.le⟩ _ hz)

end PeriodicAcoustic.Class40
