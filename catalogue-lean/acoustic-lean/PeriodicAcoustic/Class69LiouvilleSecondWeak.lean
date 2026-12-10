import PeriodicAcoustic.Class69LiouvilleWeakSeparation

/-! The second Liouville principal tensor has the exact weak eigenvalue
obtained by diagonalizing the first partial pencil in a weighted block. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped Matrix InnerProductSpace ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private theorem transverseWeightedPair_conj (V : C(TransverseCell,ℝ)) (v u : TransverseL2) :
    conj (transverseWeightedPair V v u) = transverseWeightedPair V u v := by
  rw [← inner_transversePotential_weightedPair,inner_conj_symm,← inner_transversePotential_weightedPair]
  exact (transversePotential_isSymmetric V V.continuous) u v

namespace LiouvilleProfiles

variable (p : LiouvilleProfiles)

private theorem diagonal₂_first :
    p.diagonal₂ 0 = transverseCoordinatePotential 1 (ContinuousMap.const _ p.d₀ + p.v) := by
  ext y
  rfl

private theorem diagonal₂_second :
    p.diagonal₂ 1 = transverseCoordinatePotential 0 (ContinuousMap.const _ p.d₀ - p.u) := by
  ext y
  rfl

private theorem second_potential_kinetic_eigen (E energy ν : ℝ) (f : transverseKineticDomain)
    (h : separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) f+
      separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy)) f = 0)
    (hν : separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) f =
      (ν:ℂ) • f.val) :
    transversePotentialLinear (p.diagonal₂ 0) (transversePartialKinetic 0 f)+
      transversePotentialLinear (p.diagonal₂ 1) (transversePartialKinetic 1 f)-
      (E:ℂ) • transversePotentialLinear p.potential₂ f.val =
        ((p.d₀*energy+ν:ℝ):ℂ) • transversePotentialLinear p.mass f.val := by
  let K₀ := transversePartialKinetic 0 f
  let K₁ := transversePartialKinetic 1 f
  let V₀ := transverseCoordinatePotential 0 (p.shiftedFirst E energy)
  let V₁ := transverseCoordinatePotential 1 (p.shiftedSecond E energy)
  let M₀ := transversePotential V₀ V₀.continuous f.val
  let M₁ := transversePotential V₁ V₁.continuous f.val
  have h₀ : K₀+M₀ = (ν:ℂ) • f.val := hν
  have h₁ : K₁+M₁ = (- (ν:ℂ)) • f.val := by
    have hh := eq_neg_of_add_eq_zero_right h
    change K₁+M₁ = _ at hh
    rw [hν,← neg_smul] at hh
    exact hh
  have hK₀ : ∀ᵐ y ∂(volume : Measure TransverseCell),
      K₀ y = (ν:ℂ)*f.val y-(V₀ y:ℂ)*f.val y := by
    filter_upwards [Lp.coeFn_add K₀ M₀,Lp.coeFn_smul (ν:ℂ) f.val,
      transversePotential_ae V₀ V₀.continuous f.val] with y hAdd hSm hM
    rw [h₀] at hAdd
    change M₀ y = _ at hM
    have hh : (ν:ℂ)*f.val y = K₀ y+(V₀ y:ℂ)*f.val y := by
      calc
        _ = ((ν:ℂ) • f.val : TransverseL2) y := hSm.symm
        _ = K₀ y+(V₀ y:ℂ)*f.val y := by simpa only [Pi.add_apply,hM] using hAdd
    exact eq_sub_of_add_eq hh.symm
  have hK₁ : ∀ᵐ y ∂(volume : Measure TransverseCell),
      K₁ y = (-(ν:ℂ))*f.val y-(V₁ y:ℂ)*f.val y := by
    filter_upwards [Lp.coeFn_add K₁ M₁,Lp.coeFn_smul (-(ν:ℂ)) f.val,
      transversePotential_ae V₁ V₁.continuous f.val] with y hAdd hSm hM
    rw [h₁] at hAdd
    change M₁ y = _ at hM
    have hh : (-(ν:ℂ))*f.val y = K₁ y+(V₁ y:ℂ)*f.val y := by
      calc
        _ = ((-(ν:ℂ)) • f.val : TransverseL2) y := hSm.symm
        _ = K₁ y+(V₁ y:ℂ)*f.val y := by simpa only [Pi.add_apply,hM] using hAdd
    exact eq_sub_of_add_eq hh.symm
  let C₀ := p.diagonal₂ 0
  let C₁ := p.diagonal₂ 1
  let L₀ := transversePotential C₀ C₀.continuous K₀
  let L₁ := transversePotential C₁ C₁.continuous K₁
  let L₂ := transversePotential p.potential₂ p.potential₂.continuous f.val
  let R := transversePotential p.mass p.mass.continuous f.val
  change L₀+L₁-(E:ℂ) • L₂ = ((p.d₀*energy+ν:ℝ):ℂ) • R
  apply Lp.ext
  filter_upwards [hK₀,hK₁,transversePotential_ae C₀ C₀.continuous K₀,
    transversePotential_ae C₁ C₁.continuous K₁,transversePotential_ae p.potential₂ p.potential₂.continuous f.val,
    transversePotential_ae p.mass p.mass.continuous f.val,Lp.coeFn_add L₀ L₁,
    Lp.coeFn_sub (L₀+L₁) ((E:ℂ) • L₂),Lp.coeFn_smul (E:ℂ) L₂,
    Lp.coeFn_smul ((p.d₀*energy+ν:ℝ):ℂ) R] with y h₀ h₁ h₂ h₃ h₄ h₅ hA hS hE hR
  rw [hS,hR]
  change (L₀+L₁ : TransverseL2) y-((E:ℂ) • L₂ : TransverseL2) y = ((p.d₀*energy+ν:ℝ):ℂ)*R y
  rw [hA,hE]
  change L₀ y+L₁ y-(E:ℂ)*L₂ y = ((p.d₀*energy+ν:ℝ):ℂ)*R y
  change L₀ y = _ at h₂
  change L₁ y = _ at h₃
  change L₂ y = _ at h₄
  change R y = _ at h₅
  rw [h₂,h₃,h₄,h₅,h₀,h₁]
  change (((p.d₀+p.v (y 1):ℝ):ℂ))*((ν:ℂ)*f.val y-
      (((-E)*p.w₁ (y 0)-energy*p.u (y 0):ℝ):ℂ)*f.val y)+
    (((p.d₀-p.u (y 0):ℝ):ℂ))*((-(ν:ℂ))*f.val y-
      (((-E)*p.w₂ (y 1)-energy*p.v (y 1):ℝ):ℂ)*f.val y)-
    (E:ℂ)*((((p.d₀+p.v (y 1))*p.w₁ (y 0)+(p.d₀-p.u (y 0))*p.w₂ (y 1):ℝ):ℂ)*f.val y) =
      ((p.d₀*energy+ν:ℝ):ℂ)*(((p.u (y 0)+p.v (y 1):ℝ):ℂ)*f.val y)
  push_cast
  ring

/-- An eigenvector of the first partial pencil in the genuine first
weighted eigenspace is a common weak eigenvector of the two source
transverse tensors. -/
theorem commonWeakEigenmode_of_partialEigen (E energy ν : ℝ) (u : TransverseFormVector 0)
    (hK : u.val ∈ transverseKineticDomain)
    (hu : ContDiff ℝ ∞ (fun x : ℝ => (p.u x:ℂ)))
    (hv : ContDiff ℝ ∞ (fun x : ℝ => (p.v x:ℂ)))
    (h : separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) ⟨u.val,hK⟩+
      separatedTransversePartialPencil 1 (transverseCoordinatePotential 1 (p.shiftedSecond E energy)) ⟨u.val,hK⟩ = 0)
    (hν : separatedTransversePartialPencil 0 (transverseCoordinatePotential 0 (p.shiftedFirst E energy)) ⟨u.val,hK⟩ =
      (ν:ℂ) • u.val) :
    p.separated.IsCommonWeakEigenmode 0 E u ![energy,p.d₀*energy+ν] := by
  have hweak := p.firstWeakMode_of_sum_kernel E energy u hK h
  let C₀ : C(UnitAddCircle,ℝ) := ContinuousMap.const _ p.d₀+p.v
  let C₁ : C(UnitAddCircle,ℝ) := ContinuousMap.const _ p.d₀-p.u
  have hC₀ : ContDiff ℝ ∞ (fun x : ℝ => (C₀ x:ℂ)) := by
    simpa only [C₀,ContinuousMap.add_apply,ContinuousMap.const_apply,Complex.ofReal_add] using
      (contDiff_const (c := (p.d₀:ℂ))).add hv
  have hC₁ : ContDiff ℝ ∞ (fun x : ℝ => (C₁ x:ℂ)) := by
    simpa only [C₁,ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.ofReal_sub] using
      (contDiff_const (c := (p.d₀:ℂ))).sub hu
  intro j v
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · have hh := hweak v
    have hPot : transversePotential (p.firstPotential E) (p.firstPotential E).continuous u.val =
        (-(E:ℂ)) • transversePotential p.potential₁ p.potential₁.continuous u.val := by
      change transversePotentialLinear ((-E) • p.potential₁) u.val = _
      rw [map_smul]
      simp only [smul_apply,transversePotentialLinear_apply]
      change (((-E:ℝ):ℂ)) • transversePotential p.potential₁ p.potential₁.continuous u.val = _
      rw [Complex.ofReal_neg]
    rw [hPot,inner_smul_right,inner_transversePotential_weightedPair,neg_mul,← sub_eq_add_neg] at hh
    have hc := congrArg conj hh
    simp only [map_sub,map_mul,Complex.conj_ofReal,transverseWeightedPair_conj] at hc
    change transverseWeakForm (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) u v-
      (E:ℂ)*transverseWeightedPair p.potential₁ u.val v.val =
        (energy:ℂ)*transverseWeightedPair p.mass u.val v.val
    rw [show (fun _ : TransverseCell => (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun y => Matrix.diagonal ![(1 : C(TransverseCell,ℝ)) y,(1 : C(TransverseCell,ℝ)) y] by
      funext y
      ext i k
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> simp [Matrix.one_apply,Matrix.diagonal_apply]] at hc ⊢
    rwa [transverseWeakForm_diagonal_conj] at hc
  · have hD₀ : p.diagonal₂ 0 = transverseCoordinatePotential 1 C₀ := p.diagonal₂_first
    have hD₁ : p.diagonal₂ 1 = transverseCoordinatePotential 0 C₁ := p.diagonal₂_second
    have hL₀ := transversePartialKinetic_potential_weak 0 (transverseCoordinatePotential 1 C₀)
      (transverseCoordinatePotential_smooth 1 C₀ hC₀)
      (transverseCoordinatePotential_off_momentum 0 1 Fin.zero_ne_one C₀) v u hK
    have hL₁ := transversePartialKinetic_potential_weak 1 (transverseCoordinatePotential 0 C₁)
      (transverseCoordinatePotential_smooth 0 C₁ hC₁)
      (transverseCoordinatePotential_off_momentum 1 0 (Ne.symm Fin.zero_ne_one) C₁) v u hK
    have hs := p.second_potential_kinetic_eigen E energy ν ⟨u.val,hK⟩ h hν
    have hh := congrArg (inner ℂ v.val) hs
    simp only [inner_add_right,inner_sub_right,inner_smul_right,transversePotentialLinear_apply] at hh
    rw [hD₀,hD₁,← hL₀,← hL₁,← transverseWeakForm_diagonalPotential,
      ← hD₀,← hD₁,inner_transversePotential_weightedPair,inner_transversePotential_weightedPair] at hh
    have hc := congrArg conj hh
    simp only [map_sub,map_mul,Complex.conj_ofReal,transverseWeightedPair_conj,transverseWeakForm_diagonal_conj] at hc
    have hT : (fun y i j => p.separated.transverseTensor 1 i j y) =
        fun y : TransverseCell => Matrix.diagonal ![p.diagonal₂ 0 y,p.diagonal₂ 1 y] := by
      funext y i k
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> simp [separated,Matrix.diagonal_apply] <;> split <;> rfl
    change transverseWeakForm (fun y i j => p.separated.transverseTensor 1 i j y) u v-
      (E:ℂ)*transverseWeightedPair p.potential₂ u.val v.val =
        ((p.d₀*energy+ν:ℝ):ℂ)*transverseWeightedPair p.mass u.val v.val
    rw [hT]
    exact hc

end LiouvilleProfiles

end PeriodicAcoustic.Class69

