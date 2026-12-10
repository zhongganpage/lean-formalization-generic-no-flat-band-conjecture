import PeriodicAcoustic.Class52IndexGeometry

/-! Exact computable seed and two-stage padding for the wider Class 54
and Class 55 windows. The larger seed box is valid through 20.70. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

open Class49

private def wideSeedBox : Finset Index :=
  ((Finset.range 33).product ((Finset.range 5).product (Finset.range 5))).image
    (fun p => g ((p.1 : ℤ)-16) ((p.2.1 : ℤ)-2) ((p.2.2 : ℤ)-2))

private theorem wideTransverse_bounds (m : ℤ) (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hm : (2*(m : ℝ)+γ)^2 ≤ 207/10) : -2 ≤ m ∧ m ≤ 2 := by
  have h := (sq_lt_sq₀ (abs_nonneg (2*(m : ℝ)+γ)) (by norm_num : (0 : ℝ) ≤ 5)).mp
    (by rw [sq_abs]; linarith only [hm] : |2*(m : ℝ)+γ|^2 < (5:ℝ)^2)
  have hl : (-3 : ℝ) < (m : ℝ) := by linarith only [(abs_lt.mp h).1,hγ.2]
  have hu : (m : ℝ) < 3 := by linarith only [(abs_lt.mp h).2,hγ.1]
  have hl' : (-3 : ℤ) < m := by exact_mod_cast hl
  have hu' : m < 3 := by exact_mod_cast hu
  omega

private theorem wideSeedBox_complete (γ₁ γ₂ upper : ℝ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 207/10)
    (hd : physicalStencilDiagonal γ₁ γ₂ r ≤ upper) : r ∈ wideSeedBox := by
  have hx := sq_nonneg (2*(r 1 : ℝ)+γ₁)
  have hy := sq_nonneg (2*(r 2 : ℝ)+γ₂)
  have ha := sq_nonneg (r 0 : ℝ)
  dsimp only [physicalStencilDiagonal] at hd
  have ht : |(r 0 : ℝ)| < 17 := by
    apply (sq_lt_sq₀ (abs_nonneg (r 0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 17)).mp
    rw [sq_abs]
    linarith only [hd,hu,hx,hy]
  have htl : (-17 : ℤ) < r 0 := by exact_mod_cast (abs_lt.mp ht).1
  have htu : r 0 < 17 := by exact_mod_cast (abs_lt.mp ht).2
  have hb₁ : -2 ≤ r 1 ∧ r 1 ≤ 2 := by
    apply wideTransverse_bounds (r 1) γ₁ h₁
    linarith only [hd,hu,ha,hy]
  have hb₂ : -2 ≤ r 2 ∧ r 2 ≤ 2 := by
    apply wideTransverse_bounds (r 2) γ₂ h₂
    linarith only [hd,hu,ha,hx]
  let a := (r 0+16).toNat
  let b := (r 1+2).toNat
  let c := (r 2+2).toNat
  have ha' : (a : ℤ) = r 0+16 := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = r 1+2 := Int.toNat_of_nonneg (by omega)
  have hc' : (c : ℤ) = r 2+2 := Int.toNat_of_nonneg (by omega)
  apply Finset.mem_image.mpr
  refine ⟨(a,b,c),?_,?_⟩
  · have hla : a < 33 := by omega
    have hlb : b < 5 := by omega
    have hlc : c < 5 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hla,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlb,Finset.mem_range.mpr hlc⟩⟩
  · change g ((a : ℤ)-16) ((b : ℤ)-2) ((c : ℤ)-2) = r
    rw [ha',hb',hc',add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
    funext i
    fin_cases i <;> rfl

/-- The active diagonal seed for the wider fixed-coefficient windows. -/
def wideSeed (γ₁ γ₂ upper : ℚ) : Finset Index :=
  wideSeedBox.filter fun r => r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ upper

theorem mem_wideSeed_iff (γ₁ γ₂ upper : ℚ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 207/10) :
    r ∈ wideSeed γ₁ γ₂ upper ↔ r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ upper := by
  rw [wideSeed,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hreal : (rationalStencilDiagonal γ₁ γ₂ r : ℝ) ≤ (upper : ℝ) := by exact_mod_cast h.2
  rw [rationalStencilDiagonal_cast] at hreal
  have huCast : (upper : ℝ) ≤ ((207/10 : ℚ) : ℝ) := by exact_mod_cast hu
  have huReal : (upper : ℝ) ≤ 207/10 := by simpa using huCast
  exact wideSeedBox_complete (γ₁ : ℝ) (γ₂ : ℝ) (upper : ℝ) r
    ⟨by exact_mod_cast h₁.1,by exact_mod_cast h₁.2⟩
    ⟨by exact_mod_cast h₂.1,by exact_mod_cast h₂.2⟩ huReal hreal

/-- A round using just the shifts of the dominant second axial harmonic. -/
def dominantPad (F : Finset Index) : Finset Index :=
  (F ∪ F.image (fun r => r+g 2 0 1) ∪ F.image (fun r => r-g 2 0 1)).filter
    fun r => r 0 ≠ 0

theorem mem_dominantPad_iff (F : Finset Index) (r : Index) :
    r ∈ dominantPad F ↔ r 0 ≠ 0 ∧
      (r ∈ F ∨ (∃ s ∈ F, s+g 2 0 1 = r) ∨ ∃ s ∈ F, s-g 2 0 1 = r) := by
  simp only [dominantPad,Finset.mem_filter,Finset.mem_union,Finset.mem_image]
  rw [and_comm,or_assoc]

/-- First apply all-stencil padding p times, then dominant-only padding q times. -/
def widePadded (γ₁ γ₂ upper : ℚ) (p q : ℕ) : Finset Index :=
  dominantPad^[q] (class52Pad^[p] (wideSeed γ₁ γ₂ upper))

private theorem iterate_pads_has_old_label (F : Finset Index) (r : Index)
    (h : r ∈ F) (hr : r 0 ≠ 0) (p q : ℕ) :
    r ∈ dominantPad^[q] (class52Pad^[p] F) := by
  have hp : r ∈ class52Pad^[p] F := by
    induction p with
    | zero => exact h
    | succ p ih =>
      rw [Function.iterate_succ_apply']
      exact (mem_class52Pad_iff _ _).mpr ⟨hr,Or.inl ih⟩
  induction q with
  | zero => exact hp
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact (mem_dominantPad_iff _ _).mpr ⟨hr,Or.inl ih⟩

theorem widePadded_nonzero_axial (γ₁ γ₂ upper : ℚ) (p q : ℕ) {r : Index}
    (hr : r ∈ widePadded γ₁ γ₂ upper p q) : r 0 ≠ 0 := by
  unfold widePadded at hr
  cases q with
  | succ q =>
    rw [Function.iterate_succ_apply'] at hr
    exact (mem_dominantPad_iff _ _).mp hr |>.1
  | zero =>
    change r ∈ class52Pad^[p] (wideSeed γ₁ γ₂ upper) at hr
    cases p with
    | succ p =>
      rw [Function.iterate_succ_apply'] at hr
      exact (mem_class52Pad_iff _ _).mp hr |>.1
    | zero => exact (Finset.mem_filter.mp hr).2.1

/-- The wider padded set contains every active physical mode below the
upper endpoint, so the entire mean-zero exterior is strictly higher. -/
theorem widePadded_complete (γ₁ γ₂ upper : ℚ) (p q : ℕ)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 207/10)
    (r : Index) (hr : r 0 ≠ 0)
    (hd : physicalStencilDiagonal (γ₁ : ℝ) (γ₂ : ℝ) r ≤ (upper : ℝ)) :
    r ∈ widePadded γ₁ γ₂ upper p q := by
  have hq : rationalStencilDiagonal γ₁ γ₂ r ≤ upper := by
    rw [← rationalStencilDiagonal_cast] at hd
    exact_mod_cast hd
  exact iterate_pads_has_old_label _ r ((mem_wideSeed_iff _ _ _ r h₁ h₂ hu).mpr ⟨hr,hq⟩) hr p q

/-- With a fixed all-stencil core, increasing the dominant padding keeps
all old labels. This is the inclusion used in Class 55. -/
theorem widePadded_core_subset (γ₁ γ₂ upper : ℚ) (p q : ℕ) :
    widePadded γ₁ γ₂ upper p 0 ⊆ widePadded γ₁ γ₂ upper p q := by
  intro r hr
  have h0 := widePadded_nonzero_axial _ _ _ _ _ hr
  change r ∈ class52Pad^[p] (wideSeed γ₁ γ₂ upper) at hr
  exact iterate_pads_has_old_label (class52Pad^[p] (wideSeed γ₁ γ₂ upper)) r hr h0 0 q

end PeriodicAcoustic.Class52
