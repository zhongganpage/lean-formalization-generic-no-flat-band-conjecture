import PeriodicAcoustic.Class52IntervalKernelPanels
import Mathlib.Tactic.NormNum

/-! A direct exact first-pivot certificate for the smallest source panel.
A padded mode with a large positive free diagonal controls the initial
pivot through the proved decreasing-diagonal order. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

open Class49 IntervalReplay

set_option maxRecDepth 4096

attribute [local irreducible] class52Seed class52Pad class52Padded

private def smallRow : WindowRow := ⟨466, 530, 2, 2, 1, 258, 1, 307, 8⟩
private theorem smallRow_eq : smallRow = windowRow 2 := rfl
private def witness : Index := g (-7) (-3) (-2)

private theorem witness_mem_pad (γ₁ γ₂ e : ℚ)
    (hz : g (-6) (-1) (-1) ∈ class52Seed γ₁ γ₂ e) :
    witness ∈ class52Pad (class52Seed γ₁ γ₂ e) := by
  have hq : witness 0 ≠ 0 := by decide +kernel
  have h₀ : (0 : Index) ∈ squareStencilOffsets 4 := by decide +kernel
  have h₁ : g 1 2 1 ∈ squareStencilOffsets 4 := by decide +kernel
  have hs : g (-6) (-1) (-1) + ((0 : Index) - g 1 2 1) = witness := by
    funext i
    fin_cases i <;> decide
  rw [mem_class52Pad_iff]
  exact ⟨hq, Or.inr ⟨g (-6) (-1) (-1), hz, 4, 0, h₀, g 1 2 1, h₁, hs⟩⟩

private theorem witness_mem_literal_pad :
    witness ∈ class52Pad (class52Seed 1 1 ((530 : ℚ)/100)) := by
  let z := g (-6) (-1) (-1)
  have h₀ : z 0 = -6 := rfl
  have h₁ : z 1 = -1 := rfl
  have h₂ : z 2 = -1 := rfl
  have hz : z ∈ class52Seed 1 1 ((530 : ℚ)/100) := by
    apply (mem_class52Seed_iff 1 1 ((530 : ℚ)/100) z (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num [h₀, h₁, h₂, rationalStencilDiagonal]
  exact witness_mem_pad (1 : ℚ) (1 : ℚ) ((530 : ℚ)/100) hz

private theorem smallRow_indices_shape :
    smallRow.indices = class52Pad (class52Seed 1 1 ((530 : ℚ)/100)) := by
  have hg₁ : smallRow.gamma1 = 1 := by norm_num [smallRow, WindowRow.gamma1]
  have hg₂ : smallRow.gamma2 = 1 := by norm_num [smallRow, WindowRow.gamma2]
  have he : smallRow.upper = (530 : ℚ)/100 := rfl
  have hpad : smallRow.padding = 1 := rfl
  simp only [WindowRow.indices, hg₁, hg₂, he, hpad, class52Padded]

private theorem diagonal_le_first_of_mem (r : WindowRow) {q : Index} (hq : q ∈ r.indices) :
    rationalStencilDiagonal r.gamma1 r.gamma2 q ≤
      rationalStencilDiagonal r.gamma1 r.gamma2 (panelLabel r 0) := by
  let labels := class52OrderedLabels r.gamma1 r.gamma2 r.indices
  have hqmem : q ∈ labels := (mem_class52OrderedLabels r.gamma1 r.gamma2 r.indices q).mpr hq
  have hnon : labels ≠ [] := List.ne_nil_of_mem hqmem
  obtain ⟨head, tail, hL⟩ := List.exists_cons_of_ne_nil hnon
  have hhead : panelLabel r 0 = head := by
    change (labels.toArray[0]?).getD 0 = head
    simp [hL]
  rw [hhead]
  have hs := class52OrderedLabels_pairwise r.gamma1 r.gamma2 r.indices
  change labels.Pairwise _ at hs
  rw [hL, List.pairwise_cons] at hs
  rw [hL, List.mem_cons] at hqmem
  rcases hqmem with he | ht
  · rw [he]
  · exact (hs.1 q ht).elim (fun hl => hl.le) (fun he => he.1.symm.le)

private theorem gaussianDiagonal_ge (u : Index) (γ₁ γ₂ e : ℚ) (F : Finset Index) (b : Bool) :
    50 * (rationalStencilDiagonal γ₁ γ₂ u - e) ≤ (scaledGaussianMatrixEntry γ₁ γ₂ e F b u u).1 := by
  simp only [scaledGaussianMatrixEntry, ↓reduceIte]
  apply le_add_of_nonneg_right
  have hentry (j : Fin 5) (l : Index) : 0 ≤ (scaledGaussianOutputEntry j u u l).1 := by
    let a := gaussianAmplitude (gaussianSquareStencil j) u l
    change 0 ≤ ((squareWeightNumerator j : ℤ) * u 0 * u 0) *
      (a.1 * a.1 + a.2 * a.2)
    rw [mul_assoc (squareWeightNumerator j : ℤ)]
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _))
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  exact Int.cast_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hentry j l)

private theorem panelEntry_one_le {r : WindowRow} {q : Index} (hq : q ∈ r.indices)
    (b : Bool) (h : 1 ≤ 50 *
      (rationalStencilDiagonal r.gamma1 r.gamma2 q - (if b then r.upper else r.lower))) :
    1 ≤ (panelEntry r b 0 0).1 := by
  let p := panelLabel r 0
  let e := if b then r.upper else r.lower
  change 1 ≤ (if p = p ∨ p - p ∈ class52StencilDifferences then
    scaledGaussianMatrixEntry r.gamma1 r.gamma2 e r.indices b p p else (0, 0)).1
  rw [ite_eq_left (Or.inl rfl)]
  exact h.trans <| (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (diagonal_le_first_of_mem r hq) e) (by norm_num)).trans
    (gaussianDiagonal_ge p _ _ _ _ _)

private theorem witness_large (b : Bool) :
    1 ≤ 50 * (rationalStencilDiagonal smallRow.gamma1 smallRow.gamma2 witness -
      (if b then smallRow.upper else smallRow.lower)) := by
  have hg₁ : smallRow.gamma1 = 1 := by norm_num [smallRow, WindowRow.gamma1]
  have hg₂ : smallRow.gamma2 = 1 := by norm_num [smallRow, WindowRow.gamma2]
  have he : smallRow.upper = (530 : ℚ)/100 := rfl
  have he' : smallRow.lower = (466 : ℚ)/100 := rfl
  have h₀ : witness 0 = -7 := rfl
  have h₁ : witness 1 = -3 := rfl
  have h₂ : witness 2 = -2 := rfl
  cases b <;> norm_num [h₀, h₁, h₂, hg₁, hg₂, he, he', rationalStencilDiagonal]

private theorem encloseRat_pos_of_one_le {a : ℚ} (h : 1 ≤ a) :
    0 < (encloseRat a).lo := by
  have hd : 0 < (a.den : ℤ) := by exact_mod_cast a.pos
  have ha : (a.den : ℤ) ≤ a.num := by
    have hq : (1 : ℚ) ≤ (a.num : ℚ) / a.den := by rwa [Rat.num_div_den]
    rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℚ) < a.den), one_mul] at hq
    exact_mod_cast hq
  change 0 < DyadicInterval.floorDiv (a.num * DyadicInterval.scale) a.den
  rw [DyadicInterval.floorDiv, ite_eq_right hd.not_gt]
  have hm : a.num ≤ a.num * DyadicInterval.scale := by
    have hscale : (1 : ℤ) ≤ DyadicInterval.scale := by have := DyadicInterval.scale_pos; omega
    simpa using (mul_le_mul_of_nonneg_left hscale (hd.le.trans ha))
  have hp : (1 : ℤ) ≤ a.num * DyadicInterval.scale / (a.den : ℤ) :=
    (Int.le_ediv_iff_mul_le hd).mpr (by simpa using ha.trans hm)
  omega

private def PrefixOK (r : WindowRow) (b : Bool) : Prop :=
  ∃ pivot : DyadicInterval, 0 < pivot.lo ∧
    Kernel.replayFrom r.indices.card 0 1 (Kernel.panelTriangle r b) = .ok [pivot]

private theorem firstPivot_focused {r : WindowRow} {q : Index} (hq : q ∈ r.indices)
    (b : Bool) (h : 1 ≤ 50 *
      (rationalStencilDiagonal r.gamma1 r.gamma2 q - (if b then r.upper else r.lower))) :
    PrefixOK r b := by
  unfold PrefixOK
  have hn : 0 < r.indices.card := Finset.card_pos.mpr ⟨q, hq⟩
  have hp : 0 < (encloseGaussian (panelEntry r b 0 0)).re.lo :=
    encloseRat_pos_of_one_le (panelEntry_one_le hq b h)
  refine ⟨(encloseGaussian (panelEntry r b 0 0)).re, hp, ?_⟩
  rw [Kernel.replayFrom, Kernel.lookup_panelTriangle r b le_rfl hn]
  rw [ite_eq_left (Or.inl hp)]
  rfl

/-- Both literal matrices of the 258-mode row have a strictly positive
first pivot in the source order. -/
theorem row3FirstPivot_positive (b : Bool) :
    ∃ pivot : DyadicInterval, 0 < pivot.lo ∧
      Kernel.replayFrom (windowRow 2).indices.card 0 1 (Kernel.panelTriangle (windowRow 2) b) =
        .ok [pivot] := by
  have hmem : witness ∈ smallRow.indices := by
    exact Eq.mpr (congrArg (fun F : Finset Index => witness ∈ F) smallRow_indices_shape)
      witness_mem_literal_pad
  have hfirst : PrefixOK smallRow b :=
    firstPivot_focused (r := smallRow) (q := witness) hmem b (witness_large b)
  change PrefixOK (windowRow 2) b
  rwa [← smallRow_eq]

end PeriodicAcoustic.Class52
