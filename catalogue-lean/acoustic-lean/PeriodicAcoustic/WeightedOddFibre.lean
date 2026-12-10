import PeriodicAcoustic.WeightedDirichletResistance
import PeriodicAcoustic.CoordinateReflection

/-! The interval Dirichlet estimate on the odd sector of the actual
periodic weak Bloch fibre. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Topology BigOperators

namespace PeriodicAcoustic.AxialResistance

attribute [local instance] circleHaarMeasureSpace

local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local notation "μ₁" => (AddCircle.haarAddCircle : Measure Circle1)

private theorem intervalIntegral_eq_circle_integral (f : Circle1 → ℝ) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t, f t ∂μ₁ := by
  simpa only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using
    AddCircle.intervalIntegral_preimage (1:ℝ) 0 f

private theorem scalarFourierValue_odd_reflect (S : Finset Index) (c : Index → ℂ)
    (hS : ∀ n, coordinateReflection 0 n ∈ S ↔ n ∈ S)
    (hc : ∀ n, c (coordinateReflection 0 n) = -c n) (x : Cell) :
    scalarFourierValue S c (coordinateReflection 0 x) = -scalarFourierValue S c x := by
  let σ : Equiv.Perm Index :=
    ⟨coordinateReflection 0,coordinateReflection 0,
      coordinateReflection_involutive 0,coordinateReflection_involutive 0⟩
  calc
    _ = ∑ n ∈ S, c n * mFourier (coordinateReflection 0 n) x := by
      simp only [scalarFourierValue,mFourier_coordinateReflection]
    _ = ∑ n ∈ S, c (coordinateReflection 0 n) * mFourier n x := by
      apply Finset.sum_equiv σ (fun n => (hS n).symm)
      intro n _
      change c n * mFourier (coordinateReflection 0 n) x =
        c (coordinateReflection 0 (coordinateReflection 0 n)) * mFourier (coordinateReflection 0 n) x
      rw [coordinateReflection_involutive]
    _ = _ := by simp only [hc,neg_mul,Finset.sum_neg_distrib,scalarFourierValue]

private theorem centered_orbit_integral (H : Cell → ℝ) (x : Cell) :
    (∫ t, H (orbit x t) ∂μ₁) = ∫ t, H (orbit (x - Pi.single 0 (x 0)) t) ∂μ₁ := by
  let y := x - Pi.single 0 (x 0)
  have h (t : Circle1) : orbit y (t+x 0) = orbit x t := by
    change x-Pi.single 0 (x 0)+Pi.single 0 (t+x 0) = x+Pi.single 0 t
    rw [Pi.single_add]
    abel
  change _ = ∫ t, H (orbit y t) ∂μ₁
  simp_rw [← h]
  exact integral_add_right_eq_self (μ := μ₁) (fun t => H (orbit y t)) (x 0)

private theorem odd_polynomial_fibre (a : Circle1 → ℝ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (heven : Function.Even a)
    (S : Finset Index) (c : Index → ℂ)
    (hS : ∀ n, coordinateReflection 0 n ∈ S ↔ n ∈ S)
    (hc : ∀ n, c (coordinateReflection 0 n) = -c n) :
    16*(∫ x : Cell, ‖scalarFourierValue S c x‖^2) ≤ AxialResistance.resistance a *
      ∫ x : Cell, a (x 0)*‖scalarFourierValue S (shiftedCoeff 0 c) x‖^2 := by
  let f := scalarFourierValue S c
  let g := scalarFourierValue S (shiftedCoeff 0 c)
  let H (x : Cell) := ‖f x‖^2
  let G (x : Cell) := a (x 0)*‖g x‖^2
  have hH : Continuous H := (scalarFourierValue_continuous S c).norm.pow 2
  have hg : Continuous g := scalarFourierValue_continuous S _
  have hG : Continuous G := (ha.comp (continuous_apply 0)).mul (hg.norm.pow 2)
  apply integrate_orbit_bound H G hH hG 16 (AxialResistance.resistance a)
  intro x
  let y := x - Pi.single 0 (x 0)
  let F (t : ℝ) := f (orbit y t)
  let D (t : ℝ) := Complex.I * g (orbit y t)
  let b (t : ℝ) := a (t : Circle1)
  have hya (t : Circle1) : orbit y t 0 = t := by simp [y,orbit]
  have hbc : Continuous b := ha.comp (AddCircle.continuous_mk' 1)
  have hbpos (t : ℝ) : 0 < b t := hpos _
  have hbref (t : ℝ) : b (1-t) = b t := by
    change a ((1-t : ℝ) : Circle1) = a (t : Circle1)
    rw [AddCircle.coe_sub,AddCircle.coe_period,zero_sub,heven]
  have hDc : Continuous D := continuous_const.mul
    ((hg.comp (orbit_continuous_right y)).comp (AddCircle.continuous_mk' 1))
  have hder (t : ℝ) : HasDerivAt F (D t) t := by
    have hp := HasDerivAt.fun_sum (u := S) (fun n _ => (wave_translation_deriv n 0 y t).const_mul (c n))
    apply hp.congr_deriv
    dsimp [D,g,scalarFourierValue,shiftedCoeff,momentum,orbit,coordinateShift]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  have hper : Function.Periodic F 1 := by
    intro t
    change f (orbit y ((t+1 : ℝ) : Circle1)) = f (orbit y t)
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hodd : Function.Odd F := by
    intro t
    have he : orbit y ((-t : ℝ) : Circle1) =
        coordinateReflection 0 (orbit y (t : Circle1)) := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp only [coordinateReflection,ite_true,hya,AddCircle.coe_neg]
      · simp [coordinateReflection,orbit,hi]
    change f (orbit y ((-t : ℝ) : Circle1)) = -f (orbit y t)
    rw [he]
    exact scalarFourierValue_odd_reflect S c hS hc _
  have h := intervalWeighted_odd_periodic b F D hbc hbpos hbref hDc hder hper hodd
  have hI : intervalResistance b 0 1 = AxialResistance.resistance a :=
    intervalIntegral_eq_circle_integral (fun t => (a t)⁻¹)
  have hE : intervalWeightedEnergy b D 0 1 = ∫ t, G (orbit y t) ∂μ₁ := by
    rw [← intervalIntegral_eq_circle_integral]
    apply intervalIntegral.integral_congr
    intro t _
    simp [b,D,G,hya]
  rw [hI,hE,intervalIntegral_eq_circle_integral (fun t => H (orbit y t))] at h
  rw [centered_orbit_integral H x,centered_orbit_integral G x]
  exact h

/-- On the axially odd part of the periodic weak fibre at phase zero, the
full axial resistance controls the mass with the same factor sixteen as
for smooth periodic odd profiles. -/
theorem odd_periodic_weak_fibre (a : Circle1 → ℝ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (heven : Function.Even a)
    (u : FormVector 0)
    (hOdd : ∀ n, mFourierCoeff u.val (coordinateReflection 0 n) = -mFourierCoeff u.val n) :
    16*‖u.val‖^2 ≤ AxialResistance.resistance a * ∫ x : Cell, a (x 0)*‖u.grad 0 x‖^2 := by
  let b (x : Cell) := a (x 0)
  have hb : Continuous b := ha.comp (continuous_apply 0)
  have hbpos (x : Cell) : 0 < b x := hpos _
  let c := mFourierCoeff u.val
  have hg : mFourierCoeff (u.grad 0) = shiftedCoeff 0 c := funext (fun n => u.grad_coeff 0 n)
  let S' (S : Finset Index) := S ∪ S.image (coordinateReflection 0)
  have hS (S : Finset Index) (n : Index) : coordinateReflection 0 n ∈ S' S ↔ n ∈ S' S := by
    simp only [S', Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hn | ⟨m,hm,he⟩)
      · exact Or.inr ⟨coordinateReflection 0 n,hn,coordinateReflection_involutive 0 n⟩
      · exact Or.inl ((coordinateReflection_involutive 0).injective he ▸ hm)
    · rintro (hn | ⟨m,hm,rfl⟩)
      · exact Or.inr ⟨n,hn,rfl⟩
      · exact Or.inl ((coordinateReflection_involutive 0 m).symm ▸ hm)
  have hS' : Tendsto S' atTop atTop :=
    tendsto_atTop_mono (fun _ => Finset.subset_union_left) tendsto_id
  have hineq (S : Finset Index) :
      16*‖(truncateFormVector 0 (S' S) u).val‖^2 ≤ AxialResistance.resistance a *
        ‖sqrtMul b hb ((truncateFormVector 0 (S' S) u).grad 0)‖^2 := by
    rw [norm_sq_physical,sqrtMul_norm b hb hbpos]
    change 16*(∫ x, ‖fourierPolynomial (S' S) c x‖^2) ≤ AxialResistance.resistance a *
      ∫ x, b x*‖fourierPolynomial (S' S) (mFourierCoeff (u.grad 0)) x‖^2
    rw [hg,integral_congr_ae ((polynomial_ae _ _).mono fun x hx => congrArg (fun z : ℂ => ‖z‖^2) hx),
      integral_congr_ae ((polynomial_ae _ _).mono fun x hx => congrArg (fun z : ℂ => b x*‖z‖^2) hx)]
    exact odd_polynomial_fibre a ha hpos heven (S' S) c (hS S) hOdd
  change _ ≤ AxialResistance.resistance a * ∫ x : Cell, b x * ‖u.grad 0 x‖^2
  rw [← sqrtMul_norm b hb hbpos]
  exact le_of_tendsto_of_tendsto'
    ((((tendsto_truncate_val 0 u).comp hS').norm.pow 2).const_mul _)
    (((((sqrtMul b hb).continuous.tendsto _).comp ((tendsto_truncate_grad 0 u 0).comp hS')).norm.pow 2).const_mul _)
    hineq

theorem odd_periodic_weak_fibre_of_reflection (a : Circle1 → ℝ)
    (ha : Continuous a) (hpos : ∀ t, 0 < a t) (heven : Function.Even a)
    (u : FormVector 0) (hOdd : reflectedValue 0 u.val = -u.val) :
    16*‖u.val‖^2 ≤ AxialResistance.resistance a * ∫ x : Cell, a (x 0)*‖u.grad 0 x‖^2 := by
  apply odd_periodic_weak_fibre a ha hpos heven u
  intro n
  rw [← reflectedValue_coeff 0 u.val,hOdd]
  simp only [← mFourierBasis_repr,map_neg,lp.coeFn_neg,Pi.neg_apply]

end PeriodicAcoustic.AxialResistance
