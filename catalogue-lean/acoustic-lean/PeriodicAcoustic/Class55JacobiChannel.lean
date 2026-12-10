import PeriodicAcoustic.Class55JacobiTail
import PeriodicAcoustic.Class52GaussianEntries

/-! Exact output entries and conserved coordinates of the dominant channel. -/

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class55

open Class52

private abbrev hop : Index := Class49.g 2 0 1

def channel (r : Index) : ℤ × ℤ := (r 1,2*r 2-r 0)

theorem channel_add_dominantHop (r : Index) : channel (r+hop) = channel r := by
  apply Prod.ext
  · change r 1+0 = r 1
    simp
  · change 2*(r 2+1)-(r 0+2) = 2*r 2-r 0
    ring

theorem channel_adjacent_eq_dominantHop (r s : Index) (hc : channel r = channel s)
    (ha : s 0 = r 0+2) : s = r+hop := by
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  change r 1 = s 1 at h1
  change 2*r 2-r 0 = 2*s 2-s 0 at h2
  funext i
  fin_cases i
  · exact ha
  · change s 1 = r 1+0
    simp [h1]
  · change s 2 = r 2+1
    omega

private theorem hop_ne_zero : hop ≠ 0 := by
  intro h
  have hv := congrFun h 0
  change (2 : ℤ) = 0 at hv
  omega

private theorem hop_axial : hop 0 = 2 := rfl

private theorem add_hop_ne (r : Index) : r+hop ≠ r := by
  intro h
  apply hop_ne_zero
  exact add_left_cancel (h.trans (add_zero r).symm)

private theorem add_hop_twice_ne (r : Index) : r+hop+hop ≠ r := by
  intro h
  have hv := congrFun h 0
  change r 0+2+2 = r 0 at hv
  omega

private theorem outputs_dominant (r : Index) :
    gaussianOutputsFrom (gaussianSquareStencil 0) r = {r,r+hop} := by
  change ([r+0,r+hop] : List Index).toFinset = _
  simp

private theorem amplitude_dominant (r l : Index) :
    gaussianAmplitude (gaussianSquareStencil 0) r l =
      ((if r = l then 1 else 0)+(if r+hop = l then 1 else 0),0) := by
  change ((if r+0 = l then 1 else 0)+((if r+hop = l then 1 else 0)+0),
      (if r+0 = l then 0 else 0)+((if r+hop = l then 0 else 0)+0)) = _
  simp

/-- The dominant square with both incident outputs retained, before
dividing the exact Gaussian coefficients by the source scale 50. -/
def scaledIncidentEntry (r s : Index) : ℤ × ℤ :=
  ∑ l ∈ gaussianOutputsFrom (gaussianSquareStencil 0) r, scaledGaussianOutputEntry 0 r s l

theorem scaledIncidentEntry_diagonal (r : Index) :
    scaledIncidentEntry r r = (196*(r 0)^2,0) := by
  unfold scaledIncidentEntry
  rw [outputs_dominant,Finset.sum_insert (by simpa using (add_hop_ne r).symm),Finset.sum_singleton]
  have h : r ≠ r+hop := (add_hop_ne r).symm
  simp [scaledGaussianOutputEntry,amplitude_dominant,h,hop_ne_zero,
    gaussianConjProduct,squareWeightNumerator,pow_two]
  ring

theorem scaledIncidentEntry_forward (r : Index) :
    scaledIncidentEntry r (r+hop) = (98*(r 0)*(r 0+2),0) := by
  unfold scaledIncidentEntry
  rw [outputs_dominant,Finset.sum_insert (by simpa using (add_hop_ne r).symm),Finset.sum_singleton]
  have h : r ≠ r+hop := (add_hop_ne r).symm
  simp [scaledGaussianOutputEntry,amplitude_dominant,h,hop_ne_zero,add_hop_twice_ne,hop_axial,
    gaussianConjProduct,squareWeightNumerator]

/-- In the rescaled coordinates the normalized source diagonal is
(4+(a^2+(n+q)^2-u)/n^2), with the two dominant incident contributions included. -/
theorem rescaledDominantDiagonal (n a q u : ℝ) (hn : n ≠ 0) :
    ((2/25 : ℝ)*n^2+a^2+(n+q)^2+2*(49/25 : ℝ)*n^2-u)/n^2 =
      4+(a^2+(n+q)^2-u)/n^2 := by
  field_simp
  ring

end PeriodicAcoustic.Class55
