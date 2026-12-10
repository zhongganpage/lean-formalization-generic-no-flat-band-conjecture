import PeriodicAcoustic.Class69LiouvilleSourceSmooth

/-! An explicit smooth positive instance of the source Liouville
profiles, with nonconstant transverse profiles and distinct slice ratios. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private def cosineCircle : C(UnitAddCircle,ℝ) :=
  ⟨fun z => (fourier 1 z).re,Complex.continuous_re.comp (fourier 1).continuous⟩

private theorem cosineCircle_lift (z : ℝ) : cosineCircle z = Real.cos (2*Real.pi*z) := by
  change (fourier 1 (z:UnitAddCircle)).re = _
  have h : fourier 1 (z:UnitAddCircle) = Complex.exp (((2*Real.pi*z:ℝ):ℂ)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    simp; ring
  rw [h,Complex.exp_ofReal_mul_I_re]

private def cosineWave (c : ℝ) : C(UnitAddCircle,ℝ) := ContinuousMap.const _ c+cosineCircle

private theorem cosineWave_smooth (c : ℝ) : ContDiff ℝ ∞ (fun x : ℝ => cosineWave c x) := by
  change ContDiff ℝ ∞ (fun x : ℝ => c+cosineCircle x)
  simp only [cosineCircle_lift]
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private theorem cosineWave_bounds (c : ℝ) (y : UnitAddCircle) : c-1 ≤ cosineWave c y ∧ cosineWave c y ≤ c+1 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
  change c-1 ≤ c+cosineCircle x ∧ c+cosineCircle x ≤ c+1
  rw [cosineCircle_lift]
  exact ⟨by linarith only [Real.neg_one_le_cos (2*Real.pi*x)],
    by linarith only [Real.cos_le_one (2*Real.pi*x)]⟩

private theorem cosineWave_zero (c : ℝ) : cosineWave c (0:ℝ) = c+1 := by
  change c+cosineCircle (0:ℝ) = _
  rw [cosineCircle_lift,mul_zero,Real.cos_zero]

private theorem cosineWave_half (c : ℝ) : cosineWave c (1/2:ℝ) = c-1 := by
  change c+cosineCircle (1/2:ℝ) = _
  rw [cosineCircle_lift,show (2*Real.pi*(1/2):ℝ) = Real.pi by ring,Real.cos_pi,sub_eq_add_neg]

/-- Both transverse factors and the first axial weight vary. The
second scalar transverse potential is retained in the density. -/
def liouvilleExampleProfiles : LiouvilleProfiles where
  u := cosineWave 2
  v := cosineWave 3
  a := 1
  b₁ := cosineWave 2
  b₂ := 1
  w₁ := 1
  w₂ := ContinuousMap.const _ 2
  r₀ := 1
  d₀ := 4

theorem liouvilleExampleProfiles_smooth : liouvilleExampleProfiles.Smooth where
  u := cosineWave_smooth 2
  v := cosineWave_smooth 3
  a := contDiff_const
  b₁ := cosineWave_smooth 2
  b₂ := contDiff_const
  w₁ := contDiff_const
  w₂ := contDiff_const
  r₀ := contDiff_const

theorem liouvilleExampleProfiles_positive (x : UnitAddCircle) :
    0 < liouvilleExampleProfiles.a x ∧ 0 < liouvilleExampleProfiles.b₁ x ∧
    0 < liouvilleExampleProfiles.b₂ x ∧ 0 < liouvilleExampleProfiles.u x ∧
    0 < liouvilleExampleProfiles.v x ∧ liouvilleExampleProfiles.u x < liouvilleExampleProfiles.d₀ := by
  have h₂ := cosineWave_bounds 2 x
  have h₃ := cosineWave_bounds 3 x
  change (0:ℝ) < 1 ∧ 0 < cosineWave 2 x ∧ 0 < 1 ∧ 0 < cosineWave 2 x ∧
    0 < cosineWave 3 x ∧ cosineWave 2 x < 4
  exact ⟨zero_lt_one,by linarith only [h₂.1],zero_lt_one,by linarith only [h₂.1],
    by linarith only [h₃.1],by linarith only [h₂.2]⟩

theorem liouvilleExampleProfiles_density_positive (x : Cell) : 0 < liouvilleExampleProfiles.separated.density x := by
  rw [LiouvilleProfiles.separated_density_eq]
  change 0 < 1*(cosineWave 2 (x 1)+cosineWave 3 (x 2))+
    cosineWave 2 (x 0)*(1+2)+1*((4+cosineWave 3 (x 2))*1+(4-cosineWave 2 (x 1))*2)
  have h₀ := cosineWave_bounds 2 (x 0)
  have h₁ := cosineWave_bounds 2 (x 1)
  have h₂ := cosineWave_bounds 3 (x 2)
  nlinarith only [h₀.1,h₁.1,h₁.2,h₂.1]

theorem liouvilleExampleProfiles_marked_ratio :
    liouvilleExampleProfiles.b₁ (1/2:ℝ)/liouvilleExampleProfiles.b₂ (1/2:ℝ) <
      liouvilleExampleProfiles.b₁ (0:ℝ)/liouvilleExampleProfiles.b₂ (0:ℝ) := by
  change cosineWave 2 (1/2:ℝ)/1 < cosineWave 2 (0:ℝ)/1
  rw [cosineWave_half,cosineWave_zero]
  norm_num

theorem liouvilleExampleProfiles_transverse_nonconstant :
    liouvilleExampleProfiles.u (1/2:ℝ) ≠ liouvilleExampleProfiles.u (0:ℝ) ∧
    liouvilleExampleProfiles.v (1/2:ℝ) ≠ liouvilleExampleProfiles.v (0:ℝ) := by
  change cosineWave 2 (1/2:ℝ) ≠ cosineWave 2 (0:ℝ) ∧ cosineWave 3 (1/2:ℝ) ≠ cosineWave 3 (0:ℝ)
  simp only [cosineWave_half,cosineWave_zero]
  norm_num

end PeriodicAcoustic.Class69

