import PeriodicAcoustic.Class20JointReferenceDerivative
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.Floor.Ring

/-! Compactness of one axial period supplies uniform complex collars
for layered transverse symbols. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A unit axial translation, leaving all transverse parameters fixed. -/
def axialUnit : ℂ × E := (1,0)

/-- The open complex neighborhood of all real axial positions with
transverse parameters in a given set. -/
def periodicSymbolNeighborhood (δ : ℝ) (K : Set E) : Set (ℂ × E) :=
  thickening δ ((Complex.ofReal '' (univ : Set ℝ)) ×ˢ K)

omit [NormedSpace ℂ E] in
theorem isOpen_periodicSymbolNeighborhood (δ : ℝ) (K : Set E) :
    IsOpen (periodicSymbolNeighborhood δ K) :=
  isOpen_thickening

theorem periodicSymbolNeighborhood_axialShift (δ : ℝ) (K : Set E)
    (x : ℂ × E) (hx : x ∈ periodicSymbolNeighborhood δ K) (s : ℝ) :
    x+(s : ℂ) • axialUnit ∈ periodicSymbolNeighborhood δ K := by
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  obtain ⟨t, -, ht⟩ := hy.1
  apply mem_thickening_iff.mpr
  refine ⟨y+(s : ℂ) • axialUnit, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨t+s, mem_univ _, ?_⟩
    change ((t+s : ℝ) : ℂ) = y.1+(s : ℂ)*1
    rw [Complex.ofReal_add, mul_one, ht]
  · simpa [axialUnit] using hy.2
  · simpa only [dist_add_right] using hxy

/-- Uniform positivity and boundedness persist on a complex neighborhood
of a compact transverse set, simultaneously on all real axial lines. -/
theorem exists_periodicSymbolNeighborhood {K : Set E} [ProperSpace E]
    (hK : IsCompact K) {S : Set (ℂ × E)} (hS : IsOpen S)
    (hShift : ∀ x ∈ S, ∀ s : ℝ, x+(s : ℂ) • axialUnit ∈ S)
    {q : ℂ × E → ℂ} (hq : ContinuousOn q S) (hP : Function.Periodic q axialUnit)
    {a : ℝ} (ha : 0 < a)
    (hCore : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, ((t : ℂ), z) ∈ S)
    (hPositive : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, a ≤ (q ((t : ℂ), z)).re) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ periodicSymbolNeighborhood δ K ⊆ S ∧
      ∀ x ∈ periodicSymbolNeighborhood δ K, a/2 ≤ (q x).re ∧ ‖q x‖ ≤ B := by
  let C : Set (ℂ × E) := (Complex.ofReal '' Icc (0 : ℝ) 1) ×ˢ K
  let T := S ∩ (fun x => (q x).re) ⁻¹' Ioi (a/2)
  have hC : IsCompact C := (isCompact_Icc.image Complex.continuous_ofReal).prod hK
  have hT : IsOpen T :=
    (Complex.continuous_re.comp_continuousOn hq).isOpen_inter_preimage hS isOpen_Ioi
  have hCT : C ⊆ T := by
    intro x hx
    obtain ⟨t, ht, he⟩ := hx.1
    have hxEq : x = ((t : ℂ), x.2) := Prod.ext he.symm rfl
    have hqx := hPositive t ht x.2 hx.2
    refine ⟨?_, ?_⟩
    · rw [hxEq]
      exact hCore t ht x.2 hx.2
    · change a/2 < (q x).re
      rw [hxEq]
      linarith
  obtain ⟨δ,hδ,hδT⟩ := hC.exists_cthickening_subset_open hT hCT
  have hδS : cthickening δ C ⊆ S := fun x hx => (hδT hx).1
  have hBdd := ((hC.cthickening (r := δ)).image_of_continuousOn (hq.mono hδS).norm).bddAbove
  obtain ⟨B,hB⟩ := hBdd
  have hAll (x : ℂ × E) (hx : x ∈ periodicSymbolNeighborhood δ K) :
      x ∈ S ∧ a/2 ≤ (q x).re ∧ ‖q x‖ ≤ max B 0 := by
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    obtain ⟨t, -, ht⟩ := hy.1
    let k : ℤ := ⌊t⌋
    let x₀ := x-k • (axialUnit : ℂ × E)
    let y₀ := y-k • (axialUnit : ℂ × E)
    have hy₀ : y₀ ∈ C := by
      refine ⟨⟨Int.fract t, ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩, ?_⟩, ?_⟩
      · change ((Int.fract t : ℝ) : ℂ) = y.1-k • (1 : ℂ)
        simp only [Int.fract,Complex.ofReal_sub,Complex.ofReal_intCast,zsmul_eq_mul,mul_one,ht,k]
      · simpa [y₀,axialUnit] using hy.2
    have hx₀ : x₀ ∈ cthickening δ C :=
      mem_cthickening_of_dist_le x₀ y₀ δ C hy₀
        ((by simpa only [x₀,y₀,dist_sub_right] using hxy) : dist x₀ y₀ < δ).le
    have hxS : x ∈ S := by
      have hxAdd := hShift x₀ (hδS hx₀) (k : ℝ)
      simpa only [Complex.ofReal_intCast,Int.cast_smul_eq_zsmul,x₀,sub_add_cancel] using hxAdd
    have hqEq : q x₀ = q x := hP.sub_zsmul_eq k
    refine ⟨hxS, ?_, ?_⟩
    · have hpos : a/2 < (q x₀).re := (hδT hx₀).2
      rw [hqEq] at hpos
      exact hpos.le
    · have hb₀ : ‖q x₀‖ ≤ B := hB (mem_image_of_mem (fun y => ‖q y‖) hx₀)
      rw [hqEq] at hb₀
      exact hb₀.trans (le_max_left _ _)
  exact ⟨δ,max B 0,hδ,le_max_right _ _,fun x hx => (hAll x hx).1,fun x hx => (hAll x hx).2⟩

end PeriodicAcoustic.Class20
