import PeriodicAcoustic.Class69MarkedModulus
import PeriodicAcoustic.WeightedDirichletResistance

/-! Variational characterization of the rectangular marked modulus by
the least conformal energy in the first lattice cohomology class. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace PeriodicAcoustic.Class69

/-- A periodic scalar correction with continuously differentiable
coordinate sections. -/
structure MarkedEnergyCorrection where
  value : ℝ × ℝ → ℝ
  dx : ℝ × ℝ → ℝ
  dy : ℝ × ℝ → ℝ
  dx_continuous : Continuous dx
  dy_continuous : Continuous dy
  hasDerivAt_x : ∀ x y : ℝ, HasDerivAt (fun t => value (t,y)) (dx (x,y)) x
  hasDerivAt_y : ∀ x y : ℝ, HasDerivAt (fun t => value (x,t)) (dy (x,y)) y
  periodic_x : ∀ y, Function.Periodic (fun x => value (x,y)) 1
  periodic_y : ∀ x, Function.Periodic (fun y => value (x,y)) 1

/-- First marked conformal energy for the product metric
`diag(p(x)^2,q(y)^2)`. -/
def productMarkedEnergy (p q : ℝ → ℝ) (φ : MarkedEnergyCorrection) : ℝ :=
  ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1,
    q y*(p x)⁻¹*(1+φ.dx (x,y))^2 + p x*(q y)⁻¹*(φ.dy (x,y))^2

theorem productMarkedEnergy_lower (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hpos : ∀ x, 0 < p x) (hqpos : ∀ y, 0 < q y)
    (φ : MarkedEnergyCorrection) :
    (∫ y in (0:ℝ)..1, q y)/(∫ x in (0:ℝ)..1, p x) ≤ productMarkedEnergy p q φ := by
  let P := ∫ x in (0:ℝ)..1, p x
  have hP : 0 < P := intervalIntegral.intervalIntegral_pos_of_pos
    (hp.intervalIntegrable _ _) hpos zero_lt_one
  have hOne : (0:ℝ) ≤ 1 := zero_le_one
  have hpI : Continuous (fun x => (p x)⁻¹) := hp.inv₀ (fun x => (hpos x).ne')
  have hqI : Continuous (fun y => (q y)⁻¹) := hq.inv₀ (fun y => (hqpos y).ne')
  have hl (y : ℝ) : P⁻¹ ≤ ∫ x in (0:ℝ)..1, (p x)⁻¹*(1+φ.dx (x,y))^2 := by
    let F (x : ℝ) : ℂ := ((x+φ.value (x,y):ℝ) : ℂ)
    let D (x : ℝ) : ℂ := ((1+φ.dx (x,y):ℝ) : ℂ)
    have hD : Continuous D := Complex.continuous_ofReal.comp
      (continuous_const.add (φ.dx_continuous.comp (continuous_id.prodMk continuous_const)))
    have hDer (x : ℝ) : HasDerivAt F (D x) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).add (φ.hasDerivAt_x x y))
    have h := intervalWeighted_increment (fun x => (p x)⁻¹) F D hpI
      (fun x => inv_pos.mpr (hpos x)) hD hDer hOne
    have hVal : F 1-F 0 = 1 := by
      have hper := φ.periodic_x y 0
      dsimp only [F, id_eq] at *
      rw [zero_add] at hper
      rw [hper]
      push_cast
      ring
    rw [hVal, norm_one, one_pow] at h
    simp only [intervalResistance,inv_inv,intervalWeightedEnergy,D,
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    exact (inv_le_iff_one_le_mul₀ hP).mpr (by rwa [mul_comm])
  let J (z : ℝ × ℝ) := q z.1*(p z.2)⁻¹*(1+φ.dx (z.2,z.1))^2 +
    p z.2*(q z.1)⁻¹*(φ.dy (z.2,z.1))^2
  have hJ : Continuous J :=
    (((hq.comp continuous_fst).mul (hpI.comp continuous_snd)).mul
      ((continuous_const.add (φ.dx_continuous.comp continuous_swap)).pow 2)).add
      (((hp.comp continuous_snd).mul (hqI.comp continuous_fst)).mul
        ((φ.dy_continuous.comp continuous_swap).pow 2))
  have hInner (y : ℝ) : q y*P⁻¹ ≤ ∫ x in (0:ℝ)..1, J (y,x) := by
    have hi : Continuous (fun x => q y*((p x)⁻¹*(1+φ.dx (x,y))^2)) := continuous_const.mul
      (hpI.mul ((continuous_const.add (φ.dx_continuous.comp
        (continuous_id.prodMk continuous_const))).pow 2))
    have hJi : Continuous (fun x => J (y,x)) := hJ.comp (continuous_const.prodMk continuous_id)
    calc
      q y*P⁻¹ ≤ q y*∫ x in (0:ℝ)..1, (p x)⁻¹*(1+φ.dx (x,y))^2 :=
        mul_le_mul_of_nonneg_left (hl y) (hqpos y).le
      _ = ∫ x in (0:ℝ)..1, q y*((p x)⁻¹*(1+φ.dx (x,y))^2) := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on hOne (hi.intervalIntegrable _ _) (hJi.intervalIntegrable _ _)
        intro x _
        change _ ≤ q y*(p x)⁻¹*(1+φ.dx (x,y))^2 + p x*(q y)⁻¹*(φ.dy (x,y))^2
        rw [mul_assoc (q y)]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hpos x).le (inv_nonneg.mpr (hqpos y).le))
          (sq_nonneg _))
  have hI : Continuous (fun y => ∫ x in (0:ℝ)..1, J (y,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ 0 1
  calc
    _ = ∫ y in (0:ℝ)..1, q y*P⁻¹ := by rw [intervalIntegral.integral_mul_const,div_eq_mul_inv]
    _ ≤ ∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, J (y,x) :=
      intervalIntegral.integral_mono_on hOne ((hq.mul continuous_const).intervalIntegrable _ _)
        (hI.intervalIntegrable _ _) (fun y _ => hInner y)
    _ = _ := rfl

theorem productMarkedEnergy_attained (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hpos : ∀ x, 0 < p x) (hpper : Function.Periodic p 1) :
    ∃ φ : MarkedEnergyCorrection,
      productMarkedEnergy p q φ = (∫ y in (0:ℝ)..1, q y)/(∫ x in (0:ℝ)..1, p x) := by
  let P := ∫ x in (0:ℝ)..1, p x
  have hP : 0 < P := intervalIntegral.intervalIntegral_pos_of_pos
    (hp.continuous.intervalIntegrable _ _) hpos zero_lt_one
  let c := axialChartOfMeanOne (fun x => p x / P)
    (hp.div contDiff_const (fun _ => hP.ne'))
    (fun x => div_pos (hpos x) hP)
    (fun x => congrArg (fun z => z / P) (hpper x))
    (by rw [intervalIntegral.integral_div]; exact div_self hP.ne')
  let φ : MarkedEnergyCorrection :=
    { value := fun z => c.map z.1-z.1
      dx := fun z => p z.1 / P-1
      dy := 0
      dx_continuous := ((hp.continuous.comp continuous_fst).div continuous_const (fun _ => hP.ne')).sub continuous_const
      dy_continuous := continuous_const
      hasDerivAt_x := fun x _ => (c.deriv x).sub (hasDerivAt_id x)
      hasDerivAt_y := fun x y => hasDerivAt_const y (c.map x-x)
      periodic_x := fun _ x => by
        have hx := c.forward_add_int x 1
        simp only [Int.cast_one] at hx
        change c.map (x+1)-(x+1) = c.map x-x
        rw [hx]
        ring
      periodic_y := fun _ _ => rfl }
  have hpoint (x y : ℝ) : q y*(p x)⁻¹*(1+φ.dx (x,y))^2 +
      p x*(q y)⁻¹*(φ.dy (x,y))^2 = (q y/P^2)*p x := by
    change q y*(p x)⁻¹*(1+(p x/P-1))^2 + p x*(q y)⁻¹*0^2 = _
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    field_simp [(hpos x).ne',hP.ne']
    ring
  refine ⟨φ,?_⟩
  simp only [productMarkedEnergy,hpoint,intervalIntegral.integral_const_mul]
  have hfactor (y : ℝ) : q y / P^2 * P = q y/P := by field_simp [hP.ne']
  change (∫ y in (0:ℝ)..1, q y/P^2 * P) = (∫ y in (0:ℝ)..1, q y)/P
  simp only [hfactor,intervalIntegral.integral_div]

/-- The Liouville rectangular modulus is the actual least marked
conformal energy, in addition to its explicit integral formula. -/
theorem liouvilleMarkedModulus_isLeast_energy (u v : ℝ → ℝ) (s : ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : Continuous v) (huper : Function.Periodic u 1)
    (h₁ : ∀ x, u x < s) (h₂ : ∀ y, 0 < s+v y) :
    IsLeast (Set.range (productMarkedEnergy (fun x => Real.sqrt (s-u x))
      (fun y => Real.sqrt (s+v y)))) (liouvilleMarkedModulus u v s) := by
  let p (x : ℝ) := Real.sqrt (s-u x)
  let q (y : ℝ) := Real.sqrt (s+v y)
  have hpPos (x : ℝ) : 0 < p x := Real.sqrt_pos.mpr (sub_pos.mpr (h₁ x))
  have hqPos (y : ℝ) : 0 < q y := Real.sqrt_pos.mpr (h₂ y)
  have hp : ContDiff ℝ ∞ p := (contDiff_const.sub hu).sqrt (fun x => (sub_pos.mpr (h₁ x)).ne')
  have hq : Continuous q := (continuous_const.add hv).sqrt
  have hpper : Function.Periodic p 1 := fun x => by simp only [p,huper x]
  exact ⟨productMarkedEnergy_attained p q hp hpPos hpper,
    fun _ hx => by
      obtain ⟨φ,rfl⟩ := hx
      exact productMarkedEnergy_lower p q hp.continuous hq hpPos hqPos φ⟩

end PeriodicAcoustic.Class69

