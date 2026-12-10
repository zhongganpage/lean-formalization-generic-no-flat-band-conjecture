import PeriodicAcoustic.Class60ShellComponents
import PeriodicAcoustic.Class60StationaryCentralShell
import PeriodicAcoustic.Class60SignedAxialBand

/-! Matrix entries within a high shell component are exactly those of the
appropriate physical transverse line average. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class60

def stationaryFilteredTensor (A : TrigTensor) (P : TransverseLattice → Prop)
    [DecidablePred P] : TrigTensor where
  frequencies := A.frequencies.filter (fun g => P (Fin.tail g))
  background := A.background
  amplitude := A.amplitude
  background_symm := A.background_symm
  amplitude_symm g hg := A.amplitude_symm g (Finset.mem_filter.mp hg).1

theorem stationaryFilteredTensor_coefficient (A : TrigTensor) (P : TransverseLattice → Prop)
    [DecidablePred P] (h0 : P 0) (hneg : ∀ g, P (-g) ↔ P g) (q : Index) (i j : Fin 3) :
    (stationaryFilteredTensor A P).coefficient q i j =
      if P (Fin.tail q) then A.coefficient q i j else 0 := by
  classical
  let c (g : Index) : ℂ :=
    (if g = q then A.amplitude g i j else 0) + (if -g = q then star (A.amplitude g i j) else 0)
  have hc (g : Index) :
      (if P (Fin.tail g) then c g else 0) = if P (Fin.tail q) then c g else 0 := by
    by_cases hg : g = q
    · subst q
      rfl
    by_cases hng : -g = q
    · subst q
      have ht : P (Fin.tail (-g)) ↔ P (Fin.tail g) := hneg (Fin.tail g)
      by_cases hh : P (Fin.tail g)
      · rw [ite_eq_left hh, ite_eq_left (ht.mpr hh)]
      · rw [ite_eq_right hh, ite_eq_right (mt ht.mp hh)]
    · simp [c, hg, hng]
  change (if q = 0 then (A.background i j : ℂ) else 0) +
    (∑ g ∈ A.frequencies.filter (fun g => P (Fin.tail g)), c g) =
      if P (Fin.tail q) then (if q = 0 then (A.background i j : ℂ) else 0) +
        ∑ g ∈ A.frequencies, c g else 0
  rw [Finset.sum_filter]
  simp_rw [hc]
  by_cases hq : P (Fin.tail q)
  · simp only [ite_eq_left hq]
  · have hq0 : q ≠ 0 := by
      intro hz
      subst q
      exact hq h0
    simp only [ite_eq_right hq, ite_eq_right hq0, Finset.sum_const_zero, add_zero]

def stationaryLineAverage (A : TrigTensor) (q : TransverseLattice) : TrigTensor :=
  stationaryFilteredTensor A (fun r => transverseDet q r = 0)

def stationaryTransverseMean (A : TrigTensor) : TrigTensor :=
  stationaryFilteredTensor A (fun q => q = 0)

theorem stationaryLineAverage_coefficient (A : TrigTensor) (q : TransverseLattice)
    (g : Index) (i j : Fin 3) :
    (stationaryLineAverage A q).coefficient g i j =
      if transverseDet q (Fin.tail g) = 0 then A.coefficient g i j else 0 := by
  apply stationaryFilteredTensor_coefficient
  · simp [transverseDet]
  · intro r
    have h : transverseDet q (-r) = -transverseDet q r := by
      simp only [transverseDet, Pi.neg_apply]
      ring
    rw [h, neg_eq_zero]

theorem stationaryTransverseMean_coefficient (A : TrigTensor) (g : Index) (i j : Fin 3) :
    (stationaryTransverseMean A).coefficient g i j =
      if Fin.tail g = 0 then A.coefficient g i j else 0 := by
  exact stationaryFilteredTensor_coefficient A (fun q => q = 0) rfl (fun _ => neg_eq_zero) g i j

def stationaryTransverseShifts (A : TrigTensor) : Finset TransverseLattice :=
  (stationaryShifts A).image Fin.tail

def stationarySignedFourierEntry (A : TrigTensor) (a θ : ℝ) (n m : Index) : ℂ :=
  (Class48.signedRowFactor (axialMomentumSign a (n 0)) (axialMomentumSign a (m 0))
      (axialMomentum a (n 0)) (axialMomentum a (m 0)) θ / (θ : ℂ)) * A.coefficient (n - m) 0 0

theorem stationarySignedFourierEntry_eq_zero_of_outside (A : TrigTensor) (a θ : ℝ)
    (n m : Index) (h : Fin.tail n - Fin.tail m ∉ stationaryTransverseShifts A) :
    stationarySignedFourierEntry A a θ n m = 0 := by
  have hq : n - m ∉ stationaryShifts A := fun he => h (Finset.mem_image_of_mem _ he)
  have hz : n - m ≠ 0 := by
    intro hz
    exact hq (hz ▸ Finset.mem_insert_self _ _)
  have hplus : n - m ∉ A.frequencies := fun hmem =>
    hq (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
  have hminus : -(n - m) ∉ A.frequencies := fun hmem =>
    hq (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, neg_neg _⟩)))
  rw [stationarySignedFourierEntry, A.coefficient_eq_zero_of_outside _ _ _ hz hplus hminus, mul_zero]

theorem stationarySignedFourierEntry_eq_zero_between_shell_components (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (a θ e L : ℝ) (β : Fin 2 → ℝ) (n m : Index)
    (hn : anisotropicShell C β e L (Fin.tail n)) (hm : anisotropicShell C β e L (Fin.tail m))
    (hsep : ¬ anisotropicShellComponent C (stationaryTransverseShifts A) β e L
      (Fin.tail m) (Fin.tail n)) :
    stationarySignedFourierEntry A a θ n m = 0 := by
  apply stationarySignedFourierEntry_eq_zero_of_outside
  intro hmem
  have hne : Fin.tail n ≠ Fin.tail m := by
    intro he
    rw [he] at hsep
    exact hsep Relation.ReflTransGen.refl
  exact hsep (Relation.ReflTransGen.single ⟨hm, hn, hne, Finset.mem_union_left _ hmem⟩)

/-- Restricting the physical signed entries to a sufficiently high
transverse shell component gives exactly the transverse mean or one of
the material's line averages. -/
theorem stationarySignedFourierEntry_component_compression (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ : ℝ) (β : Fin 2 → ℝ) {e L : ℝ}
    (he : anisotropicShellCutoff C (stationaryTransverseShifts A) L ≤ e) (b : TransverseLattice) :
    let P := anisotropicShellComponent C (stationaryTransverseShifts A) β e L b
    (∀ n m : Index, P (Fin.tail n) → P (Fin.tail m) →
      stationarySignedFourierEntry A a θ n m =
        stationarySignedFourierEntry (stationaryTransverseMean A) a θ n m) ∨
      ∃ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 ∧
        ∀ n m : Index, P (Fin.tail n) → P (Fin.tail m) →
          stationarySignedFourierEntry A a θ n m =
            stationarySignedFourierEntry (stationaryLineAverage A q) a θ n m := by
  dsimp only
  rcases anisotropicShell_components_singleton_or_collinear C hC hpos
    (stationaryTransverseShifts A) β he b with hmean | ⟨q, hq, hq0, hline⟩
  · left
    intro n m hn hm
    have hnm : Fin.tail (n - m) = 0 := by
      change Fin.tail n - Fin.tail m = 0
      rw [hmean _ hn, hmean _ hm, sub_self]
    simp only [stationarySignedFourierEntry, stationaryTransverseMean_coefficient, ite_eq_left hnm]
  · right
    refine ⟨q, hq, hq0, ?_⟩
    intro n m hn hm
    have hnm : transverseDet q (Fin.tail (n - m)) = 0 := hline _ _ hm hn
    simp only [stationarySignedFourierEntry, stationaryLineAverage_coefficient, ite_eq_left hnm]

end PeriodicAcoustic.Class60
