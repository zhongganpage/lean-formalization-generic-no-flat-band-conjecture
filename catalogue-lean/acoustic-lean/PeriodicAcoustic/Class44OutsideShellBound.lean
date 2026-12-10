import PeriodicAcoustic.Class44OutsideDenominator
import PeriodicAcoustic.Class44RankWeightedShell

/-! Rank-weighted Hilbert–Schmidt decay outside the actual channel interval. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class38

/-- With a nonzero horizontal Fourier shift, the squared shell compression
is bounded by the source rank times the inverse square of the interval
parameter. The bound is uniform in the energy. -/
theorem physicalChannelShell_hilbertSchmidtSq_le_of_outsideChannel
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (k : Phase) (m n : ℤ) (hn : n ≠ 0)
    (E : ℝ) {L D : ℝ} (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hD : 0 < D)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax)
    (hDeriv : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax)
    (hOutside : D*Real.sqrt (E+L+1)/|(n:ℝ)| ≤
      |2*Real.pi*(m:ℝ)+k 1+(2*Real.pi*(n:ℝ))/2|) :
    let S := physicalChannelShell A hA a ha hell hAs k (E-L) (E+L) m
    let T := physicalChannelShell A hA a ha hell hAs k (E-L) (E+L) (m+n)
    let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
    shellHilbertSchmidtSq S T M ≤ (Module.finrank ℂ S : ℝ) *
      ((2*L*Hmax+2*Fmax*Dmax/Real.sqrt a)/(2*(2*Real.pi)*D))^2 := by
  let z := Real.sqrt (E+L+1)
  let p := 2*Real.pi
  let δ := 2*p*D*z
  have hp : 0 < p := by dsimp only [p]; positivity
  have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hn' : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hw : p*|(n:ℝ)| ≤ |p*(n:ℝ)| := by rw [abs_mul, abs_of_pos hp]
  have hsep : δ ≤ |(2*Real.pi*((m+n:ℤ):ℝ)+k 1)^2-(2*Real.pi*(m:ℝ)+k 1)^2| := by
    have hg := squaredMomentumGap_ge_of_outsideChannel hn' hD.le hz.le hw hOutside
    rwa [Int.cast_add, mul_add, add_right_comm (2*Real.pi*(m:ℝ)) _ (k 1)]
  have hRaw := (physicalChannelShell_hilbertSchmidt_bounds A hA a ha hell hAs hdiag
    h e hs he hfrac hstationary (k := k) (l := k) (fun _ _ => rfl)
      m n E hL hEL hδ hH hDeriv hF).2 hsep
  have hH₀ : 0 ≤ Hmax := (norm_nonneg _).trans (hH 0)
  have hD₀ : 0 ≤ Dmax := (norm_nonneg _).trans (hDeriv 0)
  have hF₀ : 0 ≤ Fmax := (norm_nonneg _).trans hF
  have hquot := shellCommutator_div_le_of_outsideScale hL hEL ha hp hD hH₀ hD₀ hF₀
  dsimp only at hRaw ⊢
  refine hRaw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hquot 2) (Nat.cast_nonneg _))
  positivity

end PeriodicAcoustic.Class44
