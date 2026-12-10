import PeriodicAcoustic.EtaCorner
import PeriodicAcoustic.RationalSchurIntervalCheck

/-! The literal unmatched family has an exact rational Fourier representation
at every rational amplitude. This connects the prescribed tensor to the
exact Schur checker without additional spectral assumptions. -/

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Inertia.R159

private def rationalFrequencies : Finset Index := Finset.univ.image Class49.freq

private theorem rationalFrequencies_eq : rationalFrequencies = Class49.frequencies := by
  ext n
  simp only [rationalFrequencies,Class49.frequencies,Finset.mem_image,Finset.mem_map,Finset.mem_univ,true_and]
  rfl

private def gaussianAxialWeight (j : Fin 9) : GaussianRat :=
  ⟨(![-60,-5,30,-15,-15,0,0,0,98] j : ℚ)/200, (![0,0,0,0,0,-20,10,10,0] j : ℚ)/200⟩

private def gaussianAxialAmplitude (n : Index) : GaussianRat :=
  ∑ j : Fin 9, if Class49.freq j = n then gaussianAxialWeight j else 0

private theorem gaussianAxialWeight_eq (j : Fin 9) :
    GaussianRat.toComplex (gaussianAxialWeight j) = Class49.weight j := by
  fin_cases j <;> norm_num [gaussianAxialWeight,Class49.weight,GaussianRat.toComplex_eq,Complex.ext_iff]

private theorem gaussianAxialAmplitude_eq (n : Index) :
    GaussianRat.toComplex (gaussianAxialAmplitude n) = Class49.amplitude n := by
  have hf : Function.Injective Class49.freq := by decide +kernel
  by_cases h : ∃ j, Class49.freq j = n
  · obtain ⟨j,rfl⟩ := h
    rw [Class49.amplitude_freq,gaussianAxialAmplitude,Finset.sum_eq_single j]
    · simpa only [ite_true] using gaussianAxialWeight_eq j
    · intro k _ hk
      exact ite_eq_right (fun he => hk (hf he))
    · simp
  · have hn (j : Fin 9) : Class49.freq j ≠ n := fun hj => h ⟨j,hj⟩
    simp [gaussianAxialAmplitude,Class49.amplitude,hn]

private def transverseMode : Index := Class49.g 1 0 0

private theorem transverseMode_mem : transverseMode ∈ rationalFrequencies := by
  exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,by decide +kernel⟩

private def gaussianTransverseAmplitude (η : ℚ) (n : Index) : GaussianRat :=
  if n = transverseMode then QuadraticAlgebra.C (η/2) else 0

/-- The axial entry uses the nine original labels. The transverse
modulation uses the label already present at `(1,0,0)`. -/
def etaRationalTensor (η : ℚ) : RationalTrigTensor where
  frequencies := rationalFrequencies
  background i j := if i = j then (if i = 0 then 33/20 else 1) else 0
  amplitude n i j := if i = j then
    if i = 0 then gaussianAxialAmplitude n
    else gaussianTransverseAmplitude (if i = 1 then η else -η) n
    else 0
  background_symm i j := by by_cases h : i = j <;> simp [h,Ne.symm]
  amplitude_symm _ _ i j := by by_cases h : i = j <;> simp [h,Ne.symm]

theorem etaRationalTensor_coefficient_offDiagonal (η : ℚ) (n : Index) {i j : Fin 3}
    (hij : i ≠ j) : (etaRationalTensor η).coefficient n i j = 0 := by
  simp [RationalTrigTensor.coefficient,etaRationalTensor,hij]

theorem etaRationalTensor_coefficient_axial (η : ℚ) (n : Index) :
    (etaRationalTensor η).coefficient n 0 0 = (etaRationalTensor 0).coefficient n 0 0 := by
  simp [RationalTrigTensor.coefficient,etaRationalTensor]

theorem etaRationalTensor_coefficient_axial_zero (η : ℚ) (n : Index)
    (h₀ : n ≠ 0) (hpos : ∀ j, Class49.freq j ≠ n) (hneg : ∀ j, -Class49.freq j ≠ n) :
    (etaRationalTensor η).coefficient n 0 0 = 0 := by
  simp only [RationalTrigTensor.coefficient,etaRationalTensor,ite_eq_right h₀,zero_add]
  apply Finset.sum_eq_zero
  intro g hg
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
  simp [hpos j,hneg j]

/-- Each transverse diagonal has only the background and the two axial
cosine coefficients, including their exact rational signs. -/
theorem etaRationalTensor_coefficient_transverse (η : ℚ) (n : Index) (i : Fin 3) (hi : i ≠ 0) :
    (etaRationalTensor η).coefficient n i i =
      (if n = 0 then QuadraticAlgebra.C 1 else 0) +
      ((if Class49.g 1 0 0 = n then QuadraticAlgebra.C ((if i = 1 then η else -η)/2) else 0) +
        (if -Class49.g 1 0 0 = n then QuadraticAlgebra.C ((if i = 1 then η else -η)/2) else 0)) := by
  simp only [RationalTrigTensor.coefficient,etaRationalTensor,ite_true,ite_eq_right hi]
  rw [Finset.sum_eq_single_of_mem transverseMode transverseMode_mem]
  · simp only [gaussianTransverseAmplitude,ite_true,transverseMode]
    congr 2
    split <;> apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  · intro g _ hg
    simp only [gaussianTransverseAmplitude,ite_eq_right hg,ite_self,star_zero,zero_add]

private theorem transverse_sum (η : ℚ) (x : Cell) :
    (∑ n ∈ rationalFrequencies, 2*(GaussianRat.toComplex (gaussianTransverseAmplitude η n) * mFourier n x).re) =
      (η : ℝ)*Class49.cosine (Class49.g 1 0 0) x := by
  rw [Finset.sum_eq_single_of_mem transverseMode transverseMode_mem]
  · simp [gaussianTransverseAmplitude,Class49.cosine,transverseMode,Complex.mul_re]
    ring
  · intro n _ hn
    simp [gaussianTransverseAmplitude,hn]

/-- Exact agreement with the literal unmatched field used by the fixed
benchmark, without altering its coefficient, period, or energy units. -/
theorem etaRationalTensor_field_eq (η : ℚ) : (etaRationalTensor η).toTrig.field = etaField (η : ℝ) := by
  funext x i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · subst i
      have h : (etaRationalTensor η).toTrig.field x 0 0 = Class49.tensor.field x 0 0 := by
        simp [RationalTrigTensor.toTrig,TrigTensor.field,etaRationalTensor,Class49.tensor,
          rationalFrequencies_eq,gaussianAxialAmplitude_eq]
      simpa [etaField] using h.trans (Class49.field_axial x)
    · by_cases h1 : i = 1
      · simpa [RationalTrigTensor.toTrig,TrigTensor.field,etaRationalTensor,etaField,hi,h1] using
          congrArg (fun r : ℝ => 1+r) (transverse_sum η x)
      · simpa [RationalTrigTensor.toTrig,TrigTensor.field,etaRationalTensor,etaField,hi,h1,sub_eq_add_neg] using
          congrArg (fun r : ℝ => 1+r) (transverse_sum (-η) x)
  · simp [RationalTrigTensor.toTrig,TrigTensor.field,etaRationalTensor,etaField,hij]

/-- The fixed rational family admits exact compact certificate covers
whenever the corresponding literal energy window is free of flat bands. -/
theorem etaField_compact_schur_cover_iff (η : ℚ) (hη : |(η : ℝ)| < 1) :
    ∃ a : ℚ, 0 < a ∧ RealElliptic (etaField (η : ℝ)) (a : ℝ) ∧
      ∀ K : Set ℝ, IsCompact K → (NoFlatOn (etaField (η : ℝ)) K ↔
        ∃ T : Finset (RationalTrigTensor.CertifiedSchurInterval (etaRationalTensor η) a
          (etaRationalTensor η).rationalUpperBound), K ⊆ ⋃ c ∈ T, c.energyInterior) := by
  have hell := etaField_elliptic (η : ℝ)
  have ha : 0 < min (1/50 : ℝ) (1-|(η : ℝ)|) := lt_min (by norm_num) (sub_pos.mpr hη)
  have h := (etaRationalTensor η).exists_rational_floor_with_finite_schurInterval_cover_iff ha
    (etaRationalTensor_field_eq η ▸ hell)
  simpa only [etaRationalTensor_field_eq] using h

/-- Every closed low-energy window strictly below the proved corner
threshold has a finite exact certificate cover for the literal tensor. -/
theorem etaField_low_schur_cover (η : ℚ) (hη : |(η : ℝ)| < 1) (u : ℝ) (hu : u < 101/200) :
    ∃ (a : ℚ) (T : Finset (RationalTrigTensor.CertifiedSchurInterval (etaRationalTensor η) a
        (etaRationalTensor η).rationalUpperBound)),
      0 < a ∧ RealElliptic (etaField (η : ℝ)) (a : ℝ) ∧
      Icc 0 (fourierEnergyUnit*u) ⊆ ⋃ c ∈ T, c.energyInterior := by
  obtain ⟨a,ha,hell,hiff⟩ := etaField_compact_schur_cover_iff η hη
  have hlow : NoFlatOn (etaField (η : ℝ)) (Icc 0 (fourierEnergyUnit*u)) := by
    intro E hE
    let e := E / fourierEnergyUnit
    have he : e ≤ u := (div_le_iff₀ fourierEnergyUnit_pos).mpr (by simpa only [mul_comm] using hE.2)
    have hEnergy : Class49.energy e = E := by
      change fourierEnergyUnit*(E/fourierEnergyUnit) = E
      rw [mul_comm,div_mul_cancel₀ _ fourierEnergyUnit_pos.ne']
    exact ⟨corner, hEnergy ▸ etaField_omitted_corner (η : ℝ) hη.le e (he.trans_lt hu)⟩
  obtain ⟨T,hT⟩ := (hiff _ isCompact_Icc).mp hlow
  exact ⟨a,T,ha,hell,hT⟩

end PeriodicAcoustic.Inertia.R159
