import PeriodicAcoustic.PhysicalShearAdjustment
import PeriodicAcoustic.AxialOpticalChart

/-! The shear with profile of integral mean, written directly in terms of
the given periodic function b. Coordinate 1 is the axial variable, and
the physical direction is (b(x₁),1,0). -/

noncomputable section
open Set MeasureTheory UnitAddTorus
open scoped ContDiff Matrix Interval
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- A zero-mean smooth periodic function has a smooth periodic primitive. -/
theorem exists_smooth_periodic_primitive (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g 1) (hmean : (∫ t in (0:ℝ)..1, g t)=0) :
    ∃ G : ℝ → ℝ, Function.Periodic G 1 ∧ ContDiff ℝ ∞ G ∧ ∀ t, HasDerivAt G (g t) t := by
  let G := fun t : ℝ => ∫ x in 0..t,g x
  have hInt (s t : ℝ) := hg.continuous.intervalIntegrable s t (μ := volume)
  have hd (t : ℝ) : HasDerivAt G (g t) t := intervalIntegral.integral_hasDerivAt_right
    (hInt 0 t) hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hd' : deriv G = g := funext fun x => (hd x).deriv
  refine ⟨G,fun t => ?_,contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,hd' ▸ hg⟩,hd⟩
  change (∫ x in 0..t+1,g x) = ∫ x in 0..t,g x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 t) (hInt t (t+1))]
  have hunit := hp.intervalIntegral_add_eq t 0
  simpa only [zero_add,hmean,add_zero] using congrArg (fun r => (∫ x in 0..t,g x)+r) hunit

def periodicShearDirection {b : ℝ → ℝ} (hp : Function.Periodic b 1) (x : Cell) : Phase :=
  ![hp.lift (x 1),1,0]

def periodicShearMark (m : ℤ) : Index := ![m,1,0]

theorem periodicShearProfile_as_rankOne (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hp : Function.Periodic b 1) (m : ℤ) (hm : (∫ t in (0:ℝ)..1,b t)=(m:ℝ)) :
    ∃ ψ : Cell → ℝ, TransverseFunction ψ ∧ ContDiff ℝ ∞ (ψ ∘ torusProjection) ∧
      shearRankOne ψ (fun j => (periodicShearMark m j:ℝ)) =
      fun x i j => periodicShearDirection hp x i * periodicShearDirection hp x j := by
  let g := fun t : ℝ => b t - (m:ℝ)
  have hg : ContDiff ℝ ∞ g := hb.sub contDiff_const
  have hpg : Function.Periodic g 1 := fun t => by simp only [g,hp t]
  have hmean : (∫ x in (0:ℝ)..1,g x)=0 := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hb.continuous.intervalIntegrable _ _) intervalIntegrable_const,hm]
    simp
  obtain ⟨G,hpG,hG,hd⟩ := exists_smooth_periodic_primitive g hg hpg hmean
  let ψ := fun x : Cell => hpG.lift (x 1)
  have htr : TransverseFunction ψ := fun x y h => congrArg hpG.lift (h 1 (by decide))
  have hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection) := by
    change ContDiff ℝ ∞ (fun y : Phase => hpG.lift ((y 1 : ℝ) : UnitAddCircle))
    simp only [Function.Periodic.lift_coe]
    exact hG.comp (contDiff_apply ℝ ℝ (1 : Fin 3))
  let d : Index := ![m,1,0]
  have hvec (x : Cell) : shearVector ψ (fun j => (d j:ℝ)) x = periodicShearDirection hp x := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    have hder : realCoordinateDeriv 1 ψ (torusProjection y)=g (y 1) := by
      have he (t : ℝ) : ψ (torusProjection y+coordinateShift 1 t)=G (y 1+t) := by
        change hpG.lift (((y 1 : ℝ) : UnitAddCircle)+(Pi.single (M := fun _ : Fin 3 => UnitAddCircle) 1 (t : UnitAddCircle)) 1)=_
        rw [Pi.single_eq_same, ← AddCircle.coe_add,Function.Periodic.lift_coe]
      have hh : HasDerivAt (fun t : ℝ => G (y 1+t)) (g (y 1)) 0 :=
        HasDerivAt.comp_const_add (y 1) 0 (by simpa only [add_zero] using hd (y 1))
      simpa only [realCoordinateDeriv,he] using hh.deriv
    rw [shearVector_components htr]
    funext j; fin_cases j <;> simp [periodicShearDirection,d,torusProjection,hder,g,Function.Periodic.lift_coe]
  refine ⟨ψ,htr,hψ,?_⟩
  change shearRankOne ψ (fun j => (d j:ℝ))=_
  funext x i j; simp only [shearRankOne,hvec]

/-- For an arbitrary smooth one-periodic b with integer mean, the rank-one
increment X⊗X with X=(b(x₁),1,0) has countably many flat-band exceptions
on the full ellipticity domain, for every bounded symmetric base A. -/
theorem periodicShearProfile_flat_parameters_countable (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b)
    (hp : Function.Periodic b 1) (m : ℤ) (hm : (∫ t in (0:ℝ)..1,b t)=(m:ℝ))
    (A : Field) (hA : BoundedField A) (hs : ∀ x i j,A x i j=A x j i) :
    let P : Field := fun x i j => periodicShearDirection hp x i * periodicShearDirection hp x j
    {s : ℝ | (∃ a>0,RealElliptic (affineField A P s) a) ∧ ¬ NoFlatOn (affineField A P s) univ}.Countable := by
  obtain ⟨ψ,htr,hψ,hP⟩ := periodicShearProfile_as_rankOne b hb hp m hm
  have hh := physicalShearRankOne_flat_parameters_countable htr hψ A hA hs (periodicShearMark m)
    ⟨1,by simp [periodicShearMark]⟩
  rwa [hP] at hh

end PeriodicAcoustic
