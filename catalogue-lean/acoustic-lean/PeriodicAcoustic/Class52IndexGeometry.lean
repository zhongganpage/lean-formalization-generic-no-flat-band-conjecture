import PeriodicAcoustic.Class52PhysicalSquares

/-! Exact finite input geometry for the Class 52 table: an explicit box
contains every active diagonal seed, then each round adds precisely the
same-stencil differences and deletes the zero axial row. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

open Class49

/-- The computational version of the diagonal uses only rational data. -/
def rationalStencilDiagonal (γ₁ γ₂ : ℚ) (r : Index) : ℚ :=
  (2/25)*(r 0 : ℚ)^2+(2*(r 1 : ℚ)+γ₁)^2+(2*(r 2 : ℚ)+γ₂)^2

theorem rationalStencilDiagonal_cast (γ₁ γ₂ : ℚ) (r : Index) :
    (rationalStencilDiagonal γ₁ γ₂ r : ℝ) = physicalStencilDiagonal γ₁ γ₂ r := by
  unfold rationalStencilDiagonal physicalStencilDiagonal
  push_cast
  rfl

private def class52SeedBox : Finset Index :=
  ((Finset.range 27).product ((Finset.range 4).product (Finset.range 4))).image
    (fun p => g ((p.1 : ℤ)-13) ((p.2.1 : ℤ)-2) ((p.2.2 : ℤ)-2))

private theorem transverse_seed_bounds (m : ℤ) (γ : ℝ) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hm : (2*(m : ℝ)+γ)^2 ≤ 149/10) : -2 ≤ m ∧ m ≤ 1 := by
  have h := (sq_lt_sq₀ (abs_nonneg (2*(m : ℝ)+γ)) (by norm_num : (0 : ℝ) ≤ 4)).mp
    (by rw [sq_abs]; linarith only [hm] : |2*(m : ℝ)+γ|^2 < (4:ℝ)^2)
  have hl : (-3 : ℝ) < (m : ℝ) := by linarith only [(abs_lt.mp h).1,hγ.2]
  have hu : (m : ℝ) < 2 := by linarith only [(abs_lt.mp h).2,hγ.1]
  have hl' : (-3 : ℤ) < m := by exact_mod_cast hl
  have hu' : m < 2 := by exact_mod_cast hu
  omega

private theorem class52SeedBox_complete (γ₁ γ₂ upper : ℝ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 149/10)
    (hd : physicalStencilDiagonal γ₁ γ₂ r ≤ upper) : r ∈ class52SeedBox := by
  have hx := sq_nonneg (2*(r 1 : ℝ)+γ₁)
  have hy := sq_nonneg (2*(r 2 : ℝ)+γ₂)
  have ha := sq_nonneg (r 0 : ℝ)
  have ht : |(r 0 : ℝ)| < 14 := by
    apply (sq_lt_sq₀ (abs_nonneg (r 0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 14)).mp
    rw [sq_abs]
    dsimp only [physicalStencilDiagonal] at hd
    linarith only [hd,hu,hx,hy]
  have htl : (-14 : ℤ) < r 0 := by exact_mod_cast (abs_lt.mp ht).1
  have htu : r 0 < 14 := by exact_mod_cast (abs_lt.mp ht).2
  have hb₁ : -2 ≤ r 1 ∧ r 1 ≤ 1 := by
    apply transverse_seed_bounds (r 1) γ₁ h₁
    dsimp only [physicalStencilDiagonal] at hd
    linarith only [hd,hu,ha,hy]
  have hb₂ : -2 ≤ r 2 ∧ r 2 ≤ 1 := by
    apply transverse_seed_bounds (r 2) γ₂ h₂
    dsimp only [physicalStencilDiagonal] at hd
    linarith only [hd,hu,ha,hx]
  let a := (r 0+13).toNat
  let b := (r 1+2).toNat
  let c := (r 2+2).toNat
  have ha' : (a : ℤ) = r 0+13 := Int.toNat_of_nonneg (by omega)
  have hb' : (b : ℤ) = r 1+2 := Int.toNat_of_nonneg (by omega)
  have hc' : (c : ℤ) = r 2+2 := Int.toNat_of_nonneg (by omega)
  unfold class52SeedBox
  apply Finset.mem_image.mpr
  refine ⟨(a,b,c),?_,?_⟩
  · have hla : a < 27 := by omega
    have hlb : b < 4 := by omega
    have hlc : c < 4 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hla,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlb,Finset.mem_range.mpr hlc⟩⟩
  · change g ((a : ℤ)-13) ((b : ℤ)-2) ((c : ℤ)-2) = r
    rw [ha',hb',hc',add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right]
    funext i
    fin_cases i <;> rfl

/-- The exact set of nonzero axial labels below the diagonal ceiling, for
all phase coordinates and ceilings covered by the source table. -/
def class52Seed (γ₁ γ₂ upper : ℚ) : Finset Index :=
  class52SeedBox.filter fun r => r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ upper

theorem class52Seed_coordinate_bounds (γ₁ γ₂ upper : ℚ) {r : Index}
    (hr : r ∈ class52Seed γ₁ γ₂ upper) :
    (-13 ≤ r 0 ∧ r 0 ≤ 13) ∧ (-2 ≤ r 1 ∧ r 1 ≤ 1) ∧ (-2 ≤ r 2 ∧ r 2 ≤ 1) := by
  have hb := (Finset.mem_filter.mp hr).1
  unfold class52SeedBox at hb
  obtain ⟨⟨a,b,c⟩,h,rfl⟩ := Finset.mem_image.mp hb
  have ha := Finset.mem_range.mp (Finset.mem_product.mp h).1
  have hc := Finset.mem_product.mp (Finset.mem_product.mp h).2
  have h₁ := Finset.mem_range.mp hc.1
  have h₂ := Finset.mem_range.mp hc.2
  change a < 27 at ha
  change b < 4 at h₁
  change c < 4 at h₂
  change (-13 ≤ (a : ℤ)-13 ∧ (a : ℤ)-13 ≤ 13) ∧
    (-2 ≤ (b : ℤ)-2 ∧ (b : ℤ)-2 ≤ 1) ∧ (-2 ≤ (c : ℤ)-2 ∧ (c : ℤ)-2 ≤ 1)
  omega

theorem mem_class52Seed_iff (γ₁ γ₂ upper : ℚ) (r : Index)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 149/10) :
    r ∈ class52Seed γ₁ γ₂ upper ↔ r 0 ≠ 0 ∧ rationalStencilDiagonal γ₁ γ₂ r ≤ upper := by
  rw [class52Seed,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have hreal : (rationalStencilDiagonal γ₁ γ₂ r : ℝ) ≤ (upper : ℝ) := by exact_mod_cast h.2
  rw [rationalStencilDiagonal_cast] at hreal
  have huCast : (upper : ℝ) ≤ ((149/10 : ℚ) : ℝ) := by exact_mod_cast hu
  have huReal : (upper : ℝ) ≤ 149/10 := by simpa using huCast
  exact class52SeedBox_complete (γ₁ : ℝ) (γ₂ : ℝ) (upper : ℝ) r
    ⟨by exact_mod_cast h₁.1,by exact_mod_cast h₁.2⟩
    ⟨by exact_mod_cast h₂.1,by exact_mod_cast h₂.2⟩ huReal hreal

private def squareStencilOffsetList (j : Fin 5) : List Index :=
  ![[0,g 2 0 1],
    [0,g 0 1 0],
    [0,g 0 1 1],
    [0,g 0 1 0,g 1 1 0,g 1 2 0],
    [0,g 0 1 0,g 1 1 1,g 1 2 1]] j

/-- The offsets of one of the five literal positive stencil squares,
represented as integers for executable padding. -/
def squareStencilOffsets (j : Fin 5) : Finset Index :=
  (squareStencilOffsetList j).toFinset

theorem squareStencilOffsets_eq (j : Fin 5) :
    squareStencilOffsets j = ((squareStencil j).map Prod.fst).toFinset := by
  fin_cases j <;> rfl

/-- Only differences from within a single stencil are used in padding. -/
def class52StencilDifferences : Finset Index :=
  Finset.univ.biUnion fun j : Fin 5 =>
    (squareStencilOffsets j).biUnion fun a =>
      (squareStencilOffsets j).image fun b => a-b

theorem mem_class52StencilDifferences_iff (d : Index) :
    d ∈ class52StencilDifferences ↔
      ∃ j : Fin 5, ∃ a ∈ squareStencilOffsets j, ∃ b ∈ squareStencilOffsets j, a-b = d := by
  simp [class52StencilDifferences,Finset.mem_biUnion,Finset.mem_image]

/-- Perform one exact source padding round. It always deletes axial label
zero, including if an arbitrary input set were to contain that label. -/
def class52Pad (F : Finset Index) : Finset Index :=
  (F ∪ F.biUnion fun r => class52StencilDifferences.image fun d => r+d).filter
    fun r => r 0 ≠ 0

theorem mem_class52Pad_iff (F : Finset Index) (r : Index) :
    r ∈ class52Pad F ↔ r 0 ≠ 0 ∧
      (r ∈ F ∨ ∃ n ∈ F, ∃ j : Fin 5, ∃ a ∈ squareStencilOffsets j,
        ∃ b ∈ squareStencilOffsets j, n+(a-b) = r) := by
  simp only [class52Pad,Finset.mem_filter,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨h|⟨n,hn,d,hd,rfl⟩,h0⟩
    · exact ⟨h0,Or.inl h⟩
    · obtain ⟨j,a,ha,b,hb,rfl⟩ := (mem_class52StencilDifferences_iff d).mp hd
      exact ⟨h0,Or.inr ⟨n,hn,j,a,ha,b,hb,rfl⟩⟩
  · rintro ⟨h0,h|⟨n,hn,j,a,ha,b,hb,rfl⟩⟩
    · exact ⟨Or.inl h,h0⟩
    · have hd := (mem_class52StencilDifferences_iff (a-b)).mpr ⟨j,a,ha,b,hb,rfl⟩
      exact ⟨Or.inr ⟨n,hn,a-b,hd,rfl⟩,h0⟩

/-- Start with the exact seed and execute the stated number of rounds. -/
def class52Padded (γ₁ γ₂ upper : ℚ) : ℕ → Finset Index
  | 0 => class52Seed γ₁ γ₂ upper
  | p+1 => class52Pad (class52Padded γ₁ γ₂ upper p)

theorem class52Seed_subset_padded (γ₁ γ₂ upper : ℚ) (p : ℕ) :
    class52Seed γ₁ γ₂ upper ⊆ class52Padded γ₁ γ₂ upper p := by
  intro r hr
  have h0 : r 0 ≠ 0 := ((Finset.mem_filter.mp hr).2).1
  induction p with
  | zero => exact hr
  | succ p ih =>
    exact (mem_class52Pad_iff (class52Padded γ₁ γ₂ upper p) r).mpr ⟨h0,Or.inl ih⟩

theorem class52Padded_nonzero_axial (γ₁ γ₂ upper : ℚ) (p : ℕ) {r : Index}
    (hr : r ∈ class52Padded γ₁ γ₂ upper p) : r 0 ≠ 0 := by
  cases p with
  | zero => exact ((Finset.mem_filter.mp hr).2).1
  | succ p => exact ((mem_class52Pad_iff _ _).mp hr).1

/-- Coverage in the real diagonal units used by the physical exterior
form. Padding preserves coverage at every round. -/
theorem class52Padded_complete (γ₁ γ₂ upper : ℚ) (p : ℕ)
    (h₁ : 0 ≤ γ₁ ∧ γ₁ ≤ 1) (h₂ : 0 ≤ γ₂ ∧ γ₂ ≤ 1) (hu : upper ≤ 149/10)
    (r : Index) (h0 : r 0 ≠ 0)
    (hd : physicalStencilDiagonal (γ₁ : ℝ) (γ₂ : ℝ) r ≤ (upper : ℝ)) :
    r ∈ class52Padded γ₁ γ₂ upper p := by
  apply class52Seed_subset_padded γ₁ γ₂ upper p
  apply (mem_class52Seed_iff γ₁ γ₂ upper r h₁ h₂ hu).mpr
  rw [← rationalStencilDiagonal_cast] at hd
  exact ⟨h0,by exact_mod_cast hd⟩

end PeriodicAcoustic.Class52
