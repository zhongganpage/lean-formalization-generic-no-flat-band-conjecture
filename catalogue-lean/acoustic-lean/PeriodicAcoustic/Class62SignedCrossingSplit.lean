import PeriodicAcoustic.Class62GlobalHighKernel

/-! Separate the finitely many crossing layers inside the strip from
the exact grouped high commutator on the full physical kernel. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65

def insideVerticalLayers (strip : ℕ) : Finset ℤ :=
  Finset.Icc (1-(strip : ℤ)) (strip : ℤ)

theorem mem_insideVerticalLayers (strip : ℕ) (r : ℤ) :
    r ∈ insideVerticalLayers strip ↔ r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip := by
  simp only [insideVerticalLayers, Finset.mem_Icc]
  omega

theorem secondCenterPairing_eq_inside_sub_fullHigh {e β : ℝ}
    (strip : ℕ) (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u
    secondCenterPairing u =
      2 * (∑ r ∈ insideVerticalLayers strip, ∑ n : Fin 4,
        (horizontalSecondCenterPairing f (highLaurentTop n) r).re) -
        (∑' k, GaussianRat.toComplex (fullHighCoefficient strip k) *
          horizontalLaurentUnitPairing f k).re := by
  classical
  dsimp only
  let f := formGraphValue 0 u
  let t (n : Fin 4) (r : ℤ) := (horizontalSecondCenterPairing f (highLaurentTop n) r).re
  let q (r : ℤ) := ∑ n : Fin 4, t n r
  have ht (n : Fin 4) : Summable (t n) :=
    summable_horizontalSecondCenterPairing_re f (highLaurentTop n)
  have hq : Summable q := summable_sum (fun n _ => ht n)
  have hQ : secondCenterPairing u = 2*(∑' r, q r) := by
    rw [secondCenterPairing_eq_sum_vertical_real]
    congr 1
    have he : (∑ n ∈ ({-1,0,1,2} : Finset ℤ), ∑' r : ℤ,
        (horizontalSecondCenterPairing f n r).re) = ∑ n : Fin 4, ∑' r : ℤ, t n r := by
      let F (n : ℤ) := ∑' r : ℤ, (horizontalSecondCenterPairing f n r).re
      change (∑ n ∈ ({-1,0,1,2} : Finset ℤ), F n) = ∑ n : Fin 4, F (highLaurentTop n)
      have hTop : (Finset.univ : Finset (Fin 4)).image highLaurentTop =
          ({-1,0,1,2} : Finset ℤ) := by decide +kernel
      rw [← hTop, Finset.sum_image]
      intro i _ j _ hij
      apply Fin.ext
      unfold highLaurentTop at hij
      omega
    rw [he, ← Summable.tsum_finsetSum (fun n _ => ht n)]
  let J := insideVerticalLayers strip
  let qIn := (J : Set ℤ).indicator q
  let qOut := ((J : Set ℤ)ᶜ).indicator q
  have hIn : Summable qIn := hq.indicator _
  have hOut : Summable qOut := hq.indicator _
  have hsplit : (∑' r, q r) = (∑ r ∈ J, q r) + ∑' r, qOut r := by
    have hAdd : (fun r => qIn r + qOut r) = q := by
      funext r
      by_cases hr : r ∈ J <;> simp [qIn, qOut, hr]
    rw [← hAdd, hIn.tsum_add hOut]
    congr 1
    apply (tsum_eq_sum (s := J) (fun r hr => by simp [qIn, hr])).trans
    exact Finset.sum_congr rfl (fun r hr => by simp [qIn, qOut, hr])
  have hHi := fullHighLaurentPairing_re_eq_exterior strip u hu
  change _ = ∑' r : ℤ, (if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else -2*q r) at hHi
  have hHi' : (∑' k, GaussianRat.toComplex (fullHighCoefficient strip k) *
      horizontalLaurentUnitPairing f k).re = (-2) * ∑' r, qOut r := by
    rw [hHi, ← tsum_mul_left]
    apply tsum_congr
    intro r
    by_cases hr : r ∈ J
    · have hc := (mem_insideVerticalLayers strip r).mp hr
      simp [hc, qOut, hr]
    · have hc : ¬ (r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip) :=
        fun h => hr ((mem_insideVerticalLayers strip r).mpr h)
      simp [hc, qOut, hr]
  rw [hQ, hsplit, hHi']
  change 2*((∑ r ∈ J, q r) + ∑' r, qOut r) = 2*(∑ r ∈ J, q r) - (-2)*(∑' r, qOut r)
  ring

end PeriodicAcoustic.Class62

