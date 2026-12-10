import PeriodicAcoustic.Class54IndexGeometry

/-! Executable diagonal seeds through 26.14 and the exact source
two-stage padding for the six Class 58 panels. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class58

open Class49 Class52

private def seedBox : Finset Index :=
  ((Finset.range 37).product ((Finset.range 7).product (Finset.range 7))).image
    (fun p => g ((p.1 : ℤ)-18) ((p.2.1 : ℤ)-3) ((p.2.2 : ℤ)-3))

private theorem transverse_seed_bounds (m : ℤ) (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hm : (2*(m : ℝ)+γ)^2 ≤ 2614/100) : -3 ≤ m ∧ m ≤ 3 := by
  have habs : |2*(m : ℝ)+γ| < 6 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)).mp
    rw [sq_abs]
    linarith only [hm]
  have hl : (-4 : ℝ) < (m : ℝ) := by linarith only [(abs_lt.mp habs).1,hγ.2]
  have hu : (m : ℝ) < 4 := by linarith only [(abs_lt.mp habs).2,hγ.1]
  have hl' : (-4 : ℤ) < m := by exact_mod_cast hl
  have hu' : m < 4 := by exact_mod_cast hu
  omega

private theorem seedBox_complete (γ₁ γ₂ upper : ℝ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 2614/100)
    (hd : physicalStencilDiagonal γ₁ γ₂ r ≤ upper) : r ∈ seedBox := by
  have hx := sq_nonneg (2*(r 1 : ℝ)+γ₁)
  have hy := sq_nonneg (2*(r 2 : ℝ)+γ₂)
  have ha := sq_nonneg (r 0 : ℝ)
  dsimp only [physicalStencilDiagonal] at hd
  have ht : |(r 0 : ℝ)| < 19 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 19)).mp
    rw [sq_abs]
    linarith only [hd,hu,hx,hy]
  have htl : (-19 : ℤ) < r 0 := by exact_mod_cast (abs_lt.mp ht).1
  have htu : r 0 < 19 := by exact_mod_cast (abs_lt.mp ht).2
  have hb₁ : -3 ≤ r 1 ∧ r 1 ≤ 3 := by
    apply transverse_seed_bounds (r 1) γ₁ h₁
    linarith only [hd,hu,ha,hy]
  have hb₂ : -3 ≤ r 2 ∧ r 2 ≤ 3 := by
    apply transverse_seed_bounds (r 2) γ₂ h₂
    linarith only [hd,hu,ha,hx]
  let a := (r 0+18).toNat
  let b := (r 1+3).toNat
  let c := (r 2+3).toNat
  have ha' : (a : ℤ) = r 0+18 := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = r 1+3 := Int.toNat_of_nonneg (by omega)
  have hc' : (c : ℤ) = r 2+3 := Int.toNat_of_nonneg (by omega)
  apply Finset.mem_image.mpr
  refine ⟨(a,b,c),?_,?_⟩
  · have hla : a < 37 := by omega
    have hlb : b < 7 := by omega
    have hlc : c < 7 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hla,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlb,Finset.mem_range.mpr hlc⟩⟩
  · change g ((a : ℤ)-18) ((b : ℤ)-3) ((c : ℤ)-3) = r
    rw [ha',hb',hc',add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
    funext i
    fin_cases i <;> rfl

def seed (γ₁ γ₂ upper : ℚ) : Finset Index :=
  seedBox.filter fun r => r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ upper

theorem mem_seed_iff (γ₁ γ₂ upper : ℚ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 2614/100) :
    r ∈ seed γ₁ γ₂ upper ↔ r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ upper := by
  rw [seed,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hreal : (rationalStencilDiagonal γ₁ γ₂ r : ℝ) ≤ (upper : ℝ) := by exact_mod_cast h.2
  rw [rationalStencilDiagonal_cast] at hreal
  have huCast : (upper : ℝ) ≤ ((2614/100 : ℚ) : ℝ) := by exact_mod_cast hu
  have huReal : (upper : ℝ) ≤ 2614/100 := by simpa using huCast
  exact seedBox_complete (γ₁ : ℝ) (γ₂ : ℝ) (upper : ℝ) r
    ⟨by exact_mod_cast h₁.1,by exact_mod_cast h₁.2⟩
    ⟨by exact_mod_cast h₂.1,by exact_mod_cast h₂.2⟩ huReal hreal

/-- First p all-stencil rounds, then q dominant-only rounds. -/
def padded (γ₁ γ₂ upper : ℚ) (p q : ℕ) : Finset Index :=
  dominantPad^[q] (class52Pad^[p] (seed γ₁ γ₂ upper))

private theorem mem_iterated_dominantPad_of_mem (F : Finset Index) (r : Index)
    (hr : r ∈ F) (ha : r 0 ≠ 0) (q : ℕ) : r ∈ dominantPad^[q] F := by
  induction q with
  | zero => exact hr
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact (mem_dominantPad_iff _ _).mpr ⟨ha,Or.inl ih⟩

theorem padded_nonzero_axial (γ₁ γ₂ upper : ℚ) (p q : ℕ) {r : Index}
    (hr : r ∈ padded γ₁ γ₂ upper p q) : r 0 ≠ 0 := by
  unfold padded at hr
  cases q with
  | succ q =>
    rw [Function.iterate_succ_apply'] at hr
    exact (mem_dominantPad_iff _ _).mp hr |>.1
  | zero =>
    change r ∈ class52Pad^[p] (seed γ₁ γ₂ upper) at hr
    cases p with
    | succ p =>
      rw [Function.iterate_succ_apply'] at hr
      exact (mem_class52Pad_iff _ _).mp hr |>.1
    | zero => exact (Finset.mem_filter.mp hr).2.1

theorem padded_complete (γ₁ γ₂ upper : ℚ) (p q : ℕ)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 2614/100)
    (r : Index) (hr : r 0 ≠ 0)
    (hd : physicalStencilDiagonal (γ₁ : ℝ) (γ₂ : ℝ) r ≤ (upper : ℝ)) :
    r ∈ padded γ₁ γ₂ upper p q := by
  have hq : rationalStencilDiagonal γ₁ γ₂ r ≤ upper := by
    rw [← rationalStencilDiagonal_cast] at hd
    exact_mod_cast hd
  have hSeed := (mem_seed_iff γ₁ γ₂ upper r h₁ h₂ hu).mpr ⟨hr,hq⟩
  have hCore : r ∈ class52Pad^[p] (seed γ₁ γ₂ upper) := by
    induction p with
    | zero => exact hSeed
    | succ p ih =>
      rw [Function.iterate_succ_apply']
      exact (mem_class52Pad_iff _ _).mpr ⟨hr,Or.inl ih⟩
  exact mem_iterated_dominantPad_of_mem _ r hCore hr q

theorem padded_core_subset (γ₁ γ₂ upper : ℚ) (p q : ℕ) :
    padded γ₁ γ₂ upper p 0 ⊆ padded γ₁ γ₂ upper p q := by
  intro r hr
  have h₀ := padded_nonzero_axial _ _ _ _ _ hr
  change r ∈ class52Pad^[p] (seed γ₁ γ₂ upper) at hr
  exact mem_iterated_dominantPad_of_mem _ r hr h₀ q

end PeriodicAcoustic.Class58
