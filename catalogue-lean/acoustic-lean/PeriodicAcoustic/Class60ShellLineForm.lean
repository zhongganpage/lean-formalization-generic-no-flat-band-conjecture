import PeriodicAcoustic.Class60LineAverage

/-! A common lower bound for the tested line averages gives the same
lower bound on any finite physical shell compression. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class60

/-- The real quadratic form of the exact divided signed entries on a
finite set of physical Fourier modes. -/
def stationarySignedFiniteForm (A : TrigTensor) (a θ : ℝ) (F : Finset Index)
    (u : Index → ℂ) : ℝ :=
  ∑ n ∈ F, ∑ m ∈ F, (conj (u n) * stationarySignedFourierEntry A a θ n m * u m).re

theorem stationarySignedFiniteForm_congr_entries {A B : TrigTensor} (a θ : ℝ)
    (F : Finset Index) (u : Index → ℂ)
    (h : ∀ n ∈ F, ∀ m ∈ F, stationarySignedFourierEntry A a θ n m =
      stationarySignedFourierEntry B a θ n m) :
    stationarySignedFiniteForm A a θ F u = stationarySignedFiniteForm B a θ F u := by
  unfold stationarySignedFiniteForm
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
  rw [h n hn m hm]

private def shellComponentSetoid (C : Fin 2 → Fin 2 → ℝ) (S : Finset TransverseLattice)
    (β : Fin 2 → ℝ) (e L : ℝ) : Setoid TransverseLattice where
  r := anisotropicShellComponent C S β e L
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl, fun h => anisotropicShellComponent_symm h,
    fun h g => Relation.ReflTransGen.trans h g⟩

/-- The finite shell form has the common line-test lower bound, with the
whole tensor used when there are no nonzero transverse shifts. -/
theorem stationarySignedFiniteForm_shell_lower (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ : ℝ) (β : Fin 2 → ℝ) {e L δ : ℝ}
    (he : anisotropicShellCutoff C (stationaryTransverseShifts A) L ≤ e)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ F u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm A a θ F u)
    (F : Finset Index) (hF : ∀ n ∈ F, anisotropicShell C β e L (Fin.tail n))
    (u : Index → ℂ) :
    δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤ stationarySignedFiniteForm A a θ F u := by
  classical
  let S := stationaryTransverseShifts A
  let R := shellComponentSetoid C S β e L
  let label (n : Index) : Quotient R := Quotient.mk R (Fin.tail n)
  let B := F.image label
  let G (b : Quotient R) := F.filter (fun n => label n = b)
  let q (n m : Index) := (conj (u n) * stationarySignedFourierEntry A a θ n m * u m).re
  have hMaps (n : Index) (hn : n ∈ F) : label n ∈ B := Finset.mem_image_of_mem _ hn
  have hMass : δ * (∑ n ∈ F, ‖u n‖ ^ 2) = ∑ b ∈ B, δ * ∑ n ∈ G b, ‖u n‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact congrArg (δ * ·) (Finset.sum_fiberwise_of_maps_to hMaps (fun n => ‖u n‖ ^ 2)).symm
  have hRows (b : Quotient R) (n : Index) (hn : n ∈ G b) :
      ∑ m ∈ G b, q n m = ∑ m ∈ F, q n m := by
    have hnb : n ∈ F ∧ label n = b := Finset.mem_filter.mp hn
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hmb
    have hsep : ¬ anisotropicShellComponent C S β e L (Fin.tail m) (Fin.tail n) := by
      intro hc
      have heq : label m = label n := Quotient.sound hc
      exact hmb (Finset.mem_filter.mpr ⟨hm, heq.trans hnb.2⟩)
    dsimp only [q]
    rw [stationarySignedFourierEntry_eq_zero_between_shell_components A C a θ e L β n m
      (hF n hnb.1) (hF m hm) hsep, mul_zero, zero_mul, Complex.zero_re]
  have hForm : stationarySignedFiniteForm A a θ F u =
      ∑ b ∈ B, stationarySignedFiniteForm A a θ (G b) u := by
    symm
    change (∑ b ∈ B, ∑ n ∈ G b, ∑ m ∈ G b, q n m) = ∑ n ∈ F, ∑ m ∈ F, q n m
    calc
      _ = ∑ b ∈ B, ∑ n ∈ G b, ∑ m ∈ F, q n m :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n hn => hRows b n hn
      _ = _ := Finset.sum_fiberwise_of_maps_to hMaps (fun n => ∑ m ∈ F, q n m)
  rw [hMass, hForm]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
  have hComp (n : Index) (hn : n ∈ G (label r)) :
      anisotropicShellComponent C S β e L (Fin.tail r) (Fin.tail n) := by
    have hn' : label n = label r := (Finset.mem_filter.mp hn).2
    exact Quotient.exact hn'.symm
  rcases anisotropicShell_components_singleton_or_collinear C hC hpos S β he (Fin.tail r) with
    hs | ⟨d, hd, hd0, hCompLine⟩
  · by_cases hAny : ∃ d ∈ shellSymShifts S, d ≠ 0
    · obtain ⟨d, hd, hd0⟩ := hAny
      have heq := stationarySignedFiniteForm_congr_entries a θ (G (label r)) u
        (A := A) (B := stationaryLineAverage A d)
        (fun n hn m hm => by
          have hp : Fin.tail (n - m) = 0 := by
            change Fin.tail n - Fin.tail m = 0
            rw [hs _ (hComp n hn), hs _ (hComp m hm), sub_self]
          simp only [stationarySignedFourierEntry, stationaryLineAverage_coefficient,
            hp, transverseDet, Pi.zero_apply, mul_zero, sub_zero, ite_true])
      rw [heq]
      exact hline d hd hd0 _ u
    · exact hzero (by push Not at hAny; exact hAny) _ u
  · have heq := stationarySignedFiniteForm_congr_entries a θ (G (label r)) u
      (A := A) (B := stationaryLineAverage A d)
      (fun n hn m hm => by
        have hp : transverseDet d (Fin.tail (n - m)) = 0 :=
          hCompLine _ _ (hComp m hm) (hComp n hn)
        simp only [stationarySignedFourierEntry, stationaryLineAverage_coefficient, ite_eq_left hp])
    rw [heq]
    exact hline d hd hd0 _ u

end PeriodicAcoustic.Class60
