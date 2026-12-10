import PeriodicAcoustic.Class30PositiveCompression

/-! The real block of a first harmonic has a single opposite-sign entry. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class30

def antiperiodicMomentum (n : ℤ) : ℝ := (2*(n : ℝ)+1)*Real.pi

def axialFirstHarmonicCoefficient (a₀ : ℝ) (c : ℂ) (l : ℤ) : ℂ :=
  if l = 0 then (a₀ : ℂ) else if l = 1 then c else if l = -1 then conj c else 0

def firstHarmonicRealBlock (a₀ : ℝ) (c : ℂ) (τ : ℝ) (n m : ℤ) : ℂ :=
  ((antiperiodicMomentum n*antiperiodicMomentum m-τ^2 : ℝ) : ℂ) *
    axialFirstHarmonicCoefficient a₀ c (n-m)

theorem firstHarmonic_crossing_only (a₀ : ℝ) (c : ℂ) (τ : ℝ) (n m : ℤ)
    (hn : 0 ≤ n) (hm : m < 0) :
    firstHarmonicRealBlock a₀ c τ n m =
      if n = 0 ∧ m = -1 then -((Real.pi^2+τ^2 : ℝ) : ℂ)*c else 0 := by
  by_cases h : n-m = 1
  · have hN : n = 0 := by omega
    have hM : m = -1 := by omega
    subst n
    subst m
    have hp₀ : antiperiodicMomentum 0 = Real.pi := by norm_num [antiperiodicMomentum]
    have hp₁ : antiperiodicMomentum (-1) = -Real.pi := by norm_num [antiperiodicMomentum]
    have hc : axialFirstHarmonicCoefficient a₀ c (0-(-1)) = c := by
      norm_num [axialFirstHarmonicCoefficient]
    rw [ite_eq_left ⟨rfl,rfl⟩,firstHarmonicRealBlock,hp₀,hp₁,hc]
    push_cast
    ring
  · have hzero : n-m ≠ 0 := by omega
    have hneg : n-m ≠ -1 := by omega
    have hab : ¬ (n = 0 ∧ m = -1) := by
      intro hh
      exact h (by rw [hh.1,hh.2]; norm_num)
    simp [firstHarmonicRealBlock,axialFirstHarmonicCoefficient,hzero,h,hneg,hab]

theorem norm_firstHarmonic_crossing (a₀ : ℝ) (c : ℂ) (τ : ℝ) :
    ‖firstHarmonicRealBlock a₀ c τ 0 (-1)‖ = (Real.pi^2+τ^2)*‖c‖ := by
  rw [firstHarmonic_crossing_only a₀ c τ 0 (-1) (by norm_num) (by norm_num)]
  simp only [and_self,ite_true,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi^2+τ^2)]

end PeriodicAcoustic.Class30
