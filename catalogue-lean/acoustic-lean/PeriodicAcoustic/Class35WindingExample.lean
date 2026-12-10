import PeriodicAcoustic.Class35HarmonicNoFlat
import PeriodicAcoustic.DirectionNoFlat

/-! A literal finite-Fourier winding example with full spatial frequency span. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class35.WindingExample

open PeriodicAcoustic.Class43

/-- A positive transverse amplitude with both independent transverse
frequencies. -/
def amplitudeProfile (y : TransverseCell) : ℝ :=
  3+(fourier 1 (y 0)).re/4+(fourier 1 (y 1)).re/4

theorem amplitudeProfile_continuous : Continuous amplitudeProfile := by
  have h (j : Fin 2) : Continuous (fun y : TransverseCell => (fourier 1 (y j)).re) :=
    Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply j))
  exact (continuous_const.add ((h 0).div_const 4)).add ((h 1).div_const 4)

theorem amplitudeProfile_floor (y : TransverseCell) : (5/2 : ℝ) ≤ amplitudeProfile y := by
  have h (j : Fin 2) : -(1 : ℝ) ≤ (fourier 1 (y j)).re := by
    have hx : ‖fourier 1 (y j)‖ = 1 := by simp [fourier_apply]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hx)).1
  unfold amplitudeProfile
  linarith only [h 0,h 1]

private def y₁ : Index := ![0,1,0]
private def y₂ : Index := ![0,0,1]
private def wind : Index := ![1,1,0]
private def side₁p : Index := ![1,2,0]
private def side₁m : Index := ![1,0,0]
private def side₂p : Index := ![1,1,1]
private def side₂m : Index := ![1,1,-1]

private def storedMode : Fin 7 → Index := ![y₁,y₂,wind,side₁p,side₁m,side₂p,side₂m]

private theorem storedMode_injective : Function.Injective storedMode := by decide
private theorem storedMode_ne_zero (j : Fin 7) : storedMode j ≠ 0 := by fin_cases j <;> decide
private theorem neg_storedMode_ne (i j : Fin 7) : -storedMode i ≠ storedMode j := by
  fin_cases i <;> fin_cases j <;> decide

private def storedAmplitude (r : ℝ) : Fin 7 → ℝ :=
  ![(1+r^2)/8,(1+r^2)/8,3*r,r/8,r/8,r/8,r/8]

private def amplitudeAt (r : ℝ) (g : Index) : ℝ :=
  ∑ j : Fin 7, if storedMode j = g then storedAmplitude r j else 0

private theorem amplitudeAt_stored (r : ℝ) (j : Fin 7) :
    amplitudeAt r (storedMode j) = storedAmplitude r j := by
  simp [amplitudeAt,storedMode_injective.eq_iff]

/-- A winding number of one, with the identity transverse matrix and
seven stored nonconstant Fourier modes. -/
def tensor (r : ℝ) : TrigTensor where
  frequencies := Finset.univ.image storedMode
  background := !![3*(1+r^2),0,0; 0,1,0; 0,0,1]
  amplitude g i j := if i=0 ∧ j=0 then (amplitudeAt r g : ℂ) else 0
  background_symm i j := by fin_cases i <;> fin_cases j <;> rfl
  amplitude_symm g _ i j := by simp [and_comm]

private theorem coefficient_stored (r : ℝ) (j : Fin 7) :
    (tensor r).coefficient (storedMode j) 0 0 = (storedAmplitude r j : ℂ) := by
  rw [TrigTensor.coefficient]
  simp only [tensor,storedMode_ne_zero,ite_false,zero_add]
  rw [Finset.sum_image (fun _ _ _ _ h => storedMode_injective h)]
  simp [storedMode_injective.eq_iff,neg_storedMode_ne,amplitudeAt_stored]

/-- The actual nonzero material Fourier coefficients span all three
spatial directions for every nonzero winding amplitude. -/
theorem tensor_effective_span (r : ℝ) (hr : r ≠ 0) :
    realFrequencySpan (tensor r).effectiveFrequencies = ⊤ := by
  let V := realFrequencySpan (tensor r).effectiveFrequencies
  have hmem (j : Fin 7) (hj : storedAmplitude r j ≠ 0) :
      (fun i => (storedMode j i : ℝ)) ∈ V := by
    apply Submodule.subset_span
    refine ⟨⟨storedMode j,((tensor r).mem_effectiveFrequencies _).mpr ⟨0,0,?_⟩⟩,rfl⟩
    rw [coefficient_stored]
    exact_mod_cast hj
  let e (i : Fin 3) : Phase := Pi.single i 1
  have he₀ : (fun i => (storedMode 4 i : ℝ)) = e 0 := by
    rw [show storedMode 4 = side₁m by decide]
    funext i
    fin_cases i <;> norm_num [side₁m,e,Pi.single_apply,Fin.ext_iff]
  have he₁ : (fun i => (storedMode 0 i : ℝ)) = e 1 := by
    funext i
    fin_cases i <;> norm_num [storedMode,y₁,e,Pi.single_apply,Fin.ext_iff]
  have he₂ : (fun i => (storedMode 1 i : ℝ)) = e 2 := by
    funext i
    fin_cases i <;> norm_num [storedMode,y₂,e,Pi.single_apply,Fin.ext_iff]
  have h₀ := he₀ ▸ hmem 4 (by simpa [storedAmplitude] using hr)
  have h₁ := he₁ ▸ hmem 0 (by change (1+r^2)/8 ≠ 0; positivity)
  have h₂ := he₂ ▸ hmem 1 (by change (1+r^2)/8 ≠ 0; positivity)
  apply top_unique
  intro z _
  change z ∈ V
  have hz : z = z 0 • e 0+z 1 • e 1+z 2 • e 2 := by
    funext i
    fin_cases i <;> simp [e]
  rw [hz]
  exact V.add_mem (V.add_mem (V.smul_mem _ h₀) (V.smul_mem _ h₁)) (V.smul_mem _ h₂)

private def cosMode (g : Index) (x : Cell) : ℝ := (mFourier g x).re

private theorem cosMode_product (g h : Index) (x : Cell) :
    2*cosMode g x*cosMode h x = cosMode (g+h) x+cosMode (g-h) x := by
  simp only [cosMode,sub_eq_add_neg,mFourier_add,mFourier_neg,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem windingProfile_expansion (r : ℝ) (x : Cell) :
    windingProfile amplitudeProfile r 1 x =
      (3+cosMode y₁ x/4+cosMode y₂ x/4)*(1+r^2+2*r*cosMode wind x) := by
  have hy₁ : mFourier y₁ x = fourier 1 (transversePoint x 0) := by
    simp [mFourier,Fin.prod_univ_three,y₁,transversePoint]
  have hy₂ : mFourier y₂ x = fourier 1 (transversePoint x 1) := by
    simp [mFourier,Fin.prod_univ_three,y₂,transversePoint]
  have hw : mFourier wind x = fourier 1 (transversePoint x 0)*fourier 1 (x 0) := by
    simp [mFourier,Fin.prod_univ_three,wind,transversePoint]
    ring
  rw [windingProfile_eq_firstHarmonicProfile]
  unfold axialHarmonicProfile windingCoefficient amplitudeProfile cosMode
  rw [hy₁,hy₂,hw,show ∀ (s : ℝ) (z w : ℂ), (s : ℂ)*z*w = (s : ℂ)*(z*w) by intros; ring]
  rw [Complex.re_ofReal_mul]
  ring

set_option maxHeartbeats 800000 in
private theorem tensor_axial (r : ℝ) (x : Cell) :
    (tensor r).field x 0 0 = windingProfile amplitudeProfile r 1 x := by
  rw [windingProfile_expansion]
  simp only [TrigTensor.field,tensor,Finset.sum_image (fun _ _ _ _ h => storedMode_injective h),
    and_self,ite_true,amplitudeAt_stored,Complex.re_ofReal_mul]
  change 3*(1+r^2)+∑ j : Fin 7, 2*(storedAmplitude r j*cosMode (storedMode j) x) = _
  simp only [Fin.sum_univ_succ,storedAmplitude,storedMode,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have h₁ := cosMode_product wind y₁ x
  have h₂ := cosMode_product wind y₂ x
  rw [show wind+y₁ = side₁p by decide,show wind-y₁ = side₁m by decide] at h₁
  rw [show wind+y₂ = side₂p by decide,show wind-y₂ = side₂m by decide] at h₂
  nlinarith only [congrArg (r*·) h₁,congrArg (r*·) h₂]

private def transverseIdentity (i j : Fin 2) : ℝ := if i=j then 1 else 0

/-- The finite tensor is exactly the Class 35 winding profile with
constant transverse material. -/
theorem tensor_field_eq (r : ℝ) :
    (tensor r).field = stationaryField (windingProfile amplitudeProfile r 1) (fun _ => transverseIdentity) 0 := by
  funext x i j
  have hx : stationaryField (windingProfile amplitudeProfile r 1) (fun _ => transverseIdentity) 0 x 0 0 =
      windingProfile amplitudeProfile r 1 x := by simp [stationaryField,horizontalLift]
  have hs (z : ℝ) (f : Fin 2 → ℝ) : Fin.cases z f (1 : Fin 3) = f 0 := rfl
  fin_cases i <;> fin_cases j
  · exact (tensor_axial r x).trans hx.symm
  all_goals norm_num [tensor,TrigTensor.field,stationaryField,horizontalLift,transverseIdentity,
    Fin.sum_univ_two,Matrix.cons_val_two,hs]

/-- The literal full-span winding examples have no flat band at any
energy for every positive winding amplitude below one. -/
theorem tensor_noFlatOn (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) : NoFlatOn (tensor r).field univ := by
  rw [tensor_field_eq]
  apply windingProfile_noFlatOn_constantTransverse amplitudeProfile amplitudeProfile_continuous
    (fun y => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5/2) (amplitudeProfile_floor y)) hr₀.le hr₁ 1
    transverseIdentity
  · intro i j
    simp [transverseIdentity,eq_comm]
  · intro z hz
    have he : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨j,hj⟩ := he
    have hh : ∑ i, ∑ q, transverseIdentity i q * (z i*z q) = ∑ i, (z i)^2 := by
      simp [transverseIdentity,ite_mul,sq]
    rw [hh]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j))

end PeriodicAcoustic.Class35.WindingExample
