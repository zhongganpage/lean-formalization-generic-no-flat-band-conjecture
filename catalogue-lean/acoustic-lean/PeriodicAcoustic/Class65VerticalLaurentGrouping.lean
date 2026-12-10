import PeriodicAcoustic.Class65HorizontalVerticalSummability
import PeriodicAcoustic.RationalComplexFourier

/-! Exact Gaussian coefficient grouping over a finite family of
vertical paths, each with one free integer coordinate. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class65

/-- For a prescribed output label, each path has at most one possible
vertical parameter. Sum exactly those Gaussian coefficients that share
the entire key, before taking a modulus. -/
def combinedVerticalCoefficient {ι κ : Type*} [Fintype ι]
    (key : ι → ℤ → κ) (coeff : ι → ℤ → GaussianRat)
    (outVertical : κ → ℤ) (offset : ι → ℤ) (k : κ) : GaussianRat := by
  classical
  exact ∑ i : ι, let r := outVertical k-offset i
    if key i r = k then coeff i r else 0

/-- Exact absolutely convergent Laurent regrouping, with no finite
vertical truncation of the overlapping contributions. -/
theorem tsum_verticalLaurent_eq_combined {ι κ : Type*} [Fintype ι]
    (key : ι → ℤ → κ) (coeff : ι → ℤ → GaussianRat)
    (outVertical : κ → ℤ) (offset : ι → ℤ)
    (hk : ∀ i r, outVertical (key i r) = r+offset i) (V : κ → ℂ)
    (hSum : Summable (fun a : ι × ℤ => GaussianRat.toComplex (coeff a.1 a.2)*V (key a.1 a.2))) :
    (∑' k, GaussianRat.toComplex (combinedVerticalCoefficient key coeff outVertical offset k)*V k) =
      ∑' a : ι × ℤ, GaussianRat.toComplex (coeff a.1 a.2)*V (key a.1 a.2) := by
  classical
  let K (a : ι × ℤ) := key a.1 a.2
  let F (a : ι × ℤ) := GaussianRat.toComplex (coeff a.1 a.2)*V (K a)
  rw [← tsum_eq_tsum_fiberwise F K hSum]
  apply tsum_congr
  intro k
  let s : Set (ι × ℤ) := {a | K a = k}
  let G := s.indicator F
  have hG : Summable G := hSum.indicator s
  change _ = ∑' a : s, F a
  rw [tsum_subtype, hG.tsum_prod, tsum_fintype]
  unfold combinedVerticalCoefficient
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  let r := outVertical k-offset i
  have hs (j : ℤ) (h : K (i,j) = k) : j = r := by
    have h' := hk i j
    change key i j = k at h
    rw [h] at h'
    dsimp [r]
    omega
  rw [tsum_eq_single r]
  · change GaussianRat.toComplex (if key i r = k then coeff i r else 0)*V k = G (i,r)
    by_cases hr : key i r = k
    · simp [G, s, F, K, hr]
    · simp [G, s, F, K, hr]
  · intro j hj
    have hK : K (i,j) ≠ k := fun h => hj (hs j h)
    simp [G,s,hK]

end PeriodicAcoustic.Class65
