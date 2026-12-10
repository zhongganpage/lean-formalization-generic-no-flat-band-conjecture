import PeriodicAcoustic.Class52IntervalPanels

/-! Exact leading labels for the smallest source panel, reflected through
a small list of integer triples. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class52

open Class49 IntervalReplay

set_option maxRecDepth 2048

attribute [local irreducible] class52Seed class52Pad

private abbrev Row3Triple := ℤ × ℤ × ℤ

private def toIndex (p : Row3Triple) : Index := g p.1 p.2.1 p.2.2

private theorem toIndex_injective : Function.Injective toIndex := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

private theorem toIndex_surjective : Function.Surjective toIndex := by
  intro q
  refine ⟨(q 0, q 1, q 2), ?_⟩
  funext i
  fin_cases i <;> rfl

private theorem toIndex_add (p q : Row3Triple) : toIndex (p+q) = toIndex p+toIndex q := by
  funext i
  fin_cases i <;> rfl

private def row3Seeds : List Row3Triple :=
  ([-6,-5,-4,-3,-2,-1,1,2,3,4,5,6] : List ℤ).flatMap fun a =>
    ([-1,0] : List ℤ).flatMap fun x => ([-1,0] : List ℤ).map fun y => (a,x,y)

private theorem row3Seeds_mem (p : Row3Triple) :
    p ∈ row3Seeds ↔
      p.1 ≠ 0 ∧ -6 ≤ p.1 ∧ p.1 ≤ 6 ∧ (p.2.1 = -1 ∨ p.2.1 = 0) ∧
        (p.2.2 = -1 ∨ p.2.2 = 0) := by
  rcases p with ⟨a,x,y⟩
  rw [row3Seeds,List.mem_flatMap]
  constructor
  · rintro ⟨a',ha,h⟩
    obtain ⟨x',hx,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨y',hy,he⟩ := List.mem_map.mp h'
    cases he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hx hy
    exact ⟨by omega,by omega,by omega,hx,hy⟩
  · rintro ⟨ha0,haL,haR,hx,hy⟩
    refine ⟨a,?_,List.mem_flatMap.mpr ⟨x,?_,List.mem_map.mpr ⟨y,?_,rfl⟩⟩⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
    · simpa only [List.mem_cons,List.not_mem_nil,or_false] using hy

private theorem row3Transverse (x : ℤ) (hx : (2*(x : ℚ)+1)^2 ≤ 530/100) :
    x = -1 ∨ x = 0 := by
  by_contra hn
  have hx' : x ≤ -2 ∨ 1 ≤ x := by omega
  have hAbs : |2*(x : ℚ)+1| ≥ 3 := by
    rcases hx' with hl | hu
    · have hl' : (x : ℚ) ≤ -2 := by exact_mod_cast hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hu' : (1 : ℚ) ≤ x := by exact_mod_cast hu
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hSq := (sq_le_sq₀ (by norm_num : (0 : ℚ) ≤ 3)
    (abs_nonneg (2*(x : ℚ)+1))).mpr hAbs
  rw [sq_abs] at hSq
  norm_num at hx hSq
  linarith

private theorem row3Seed_actual (p : Row3Triple) :
    toIndex p ∈ class52Seed 1 1 (530/100) ↔ p ∈ row3Seeds := by
  rcases p with ⟨a,x,y⟩
  rw [mem_class52Seed_iff _ _ _ _ (by norm_num) (by norm_num) (by norm_num), row3Seeds_mem]
  change
    (a ≠ 0 ∧ (2/25 : ℚ)*(a : ℚ)^2 + (2*(x : ℚ)+1)^2 + (2*(y : ℚ)+1)^2 ≤ 530/100) ↔ _
  have ha := sq_nonneg (a : ℚ)
  have hx := sq_nonneg (2*(x : ℚ)+1)
  have hy := sq_nonneg (2*(y : ℚ)+1)
  constructor
  · rintro ⟨ha0,h⟩
    have hX := row3Transverse x (by linarith)
    have hY := row3Transverse y (by linarith)
    have hSmallX : (2*(x : ℚ)+1)^2 = 1 := by rcases hX with rfl | rfl <;> norm_num
    have hSmallY : (2*(y : ℚ)+1)^2 = 1 := by rcases hY with rfl | rfl <;> norm_num
    rw [hSmallX,hSmallY] at h
    have hA : |(a : ℚ)| < 7 := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 7)).mp
      rw [sq_abs]
      linarith
    have haL : (-7 : ℤ) < a := by exact_mod_cast (abs_lt.mp hA).1
    have haR : a < 7 := by exact_mod_cast (abs_lt.mp hA).2
    exact ⟨ha0,by omega,by omega,hX,hY⟩
  · rintro ⟨ha0,haL,haR,hX,hY⟩
    have hL : (-6 : ℚ) ≤ a := by exact_mod_cast haL
    have hR : (a : ℚ) ≤ 6 := by exact_mod_cast haR
    have hSq := (sq_le_sq₀ (abs_nonneg (a : ℚ)) (by norm_num : (0 : ℚ) ≤ 6)).mpr
      (abs_le.mpr ⟨hL,hR⟩)
    rw [sq_abs] at hSq
    refine ⟨ha0,?_⟩
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> norm_num <;> linarith

private def row3Offsets : List Row3Triple :=
  [(-2,0,-1),(-1,-2,-1),(-1,-2,0),(-1,-1,-1),(-1,-1,0),(-1,0,-1),(-1,0,0),
    (0,-1,-1),(0,-1,0),(0,0,0),(0,1,0),(0,1,1),(1,0,0),(1,0,1),
    (1,1,0),(1,1,1),(1,2,0),(1,2,1),(2,0,1)]

private theorem row3Offsets_eq :
    (row3Offsets.map toIndex).toFinset = class52StencilDifferences := by
  decide +kernel

private theorem row3Offsets_mem (p : Row3Triple) :
    p ∈ row3Offsets ↔ toIndex p ∈ class52StencilDifferences := by
  rw [← row3Offsets_eq, List.mem_toFinset, List.mem_map]
  constructor
  · intro hp
    exact ⟨p,hp,rfl⟩
  · rintro ⟨q,hq,h⟩
    exact toIndex_injective h ▸ hq

private def row3Pool : List Row3Triple :=
  (row3Seeds.flatMap fun a => row3Offsets.map fun d => a+d).filter fun p => decide (p.1 ≠ 0)

private theorem row3Gamma1 : (windowRow 2).gamma1 = 1 := by
  change (2 : ℚ)/2 = 1
  norm_num

private theorem row3Gamma2 : (windowRow 2).gamma2 = 1 := by
  change (2 : ℚ)/2 = 1
  norm_num

private theorem row3Indices :
    (windowRow 2).indices = class52Pad (class52Seed 1 1 (530/100)) := by
  rw [WindowRow.indices, row3Gamma1, row3Gamma2,
    show (windowRow 2).padding = 1 from rfl, show (windowRow 2).upper = (530 : ℚ)/100 from rfl]
  rfl

private theorem row3Pool_mem (p : Row3Triple) :
    p ∈ row3Pool ↔ toIndex p ∈ (windowRow 2).indices := by
  rw [row3Pool,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,row3Indices,mem_class52Pad_iff]
  constructor
  · rintro ⟨⟨a,ha,h⟩,h0⟩
    obtain ⟨d,hd,hp⟩ := List.mem_map.mp h
    obtain ⟨j,x,hx,y,hy,hxy⟩ := (mem_class52StencilDifferences_iff _).mp ((row3Offsets_mem d).mp hd)
    exact ⟨h0,Or.inr ⟨toIndex a,(row3Seed_actual a).mpr ha,j,x,hx,y,hy,
      (congrArg (toIndex a + ·) hxy).trans (by rw [← toIndex_add,hp])⟩⟩
  · rintro ⟨h0,h|⟨q,hq,j,x,hx,y,hy,hxy⟩⟩
    · have hp := (row3Seed_actual p).mp h
      have hz : (0 : Row3Triple) ∈ row3Offsets := by decide
      exact ⟨⟨p,hp,List.mem_map.mpr ⟨0,hz,add_zero p⟩⟩,h0⟩
    · obtain ⟨a,rfl⟩ := toIndex_surjective q
      obtain ⟨d,hd⟩ := toIndex_surjective (x-y)
      have hD := (mem_class52StencilDifferences_iff (x-y)).mpr ⟨j,x,hx,y,hy,rfl⟩
      have hp : a+d = p := toIndex_injective (by rw [toIndex_add,hd,hxy])
      exact ⟨⟨a,(row3Seed_actual a).mp hq,List.mem_map.mpr
        ⟨d,(row3Offsets_mem d).mpr (hd.symm ▸ hD),hp⟩⟩,h0⟩

private def row3Leading : List Row3Triple := [(-7,-3,-2),(7,2,1),(-6,-3,-2)]

private def row3Diag100 (p : Row3Triple) : ℤ :=
  8*p.1^2+25*(4*p.2.1+2)^2+25*(4*p.2.2+2)^2

private theorem row3Diag100_cast (p : Row3Triple) :
    (row3Diag100 p : ℚ) = 100*rationalStencilDiagonal 1 1 (toIndex p) := by
  change ((8*p.1^2+25*(4*p.2.1+2)^2+25*(4*p.2.2+2)^2 : ℤ) : ℚ) =
    100*((2/25)*(p.1 : ℚ)^2+(2*(p.2.1 : ℚ)+1)^2+(2*(p.2.2 : ℚ)+1)^2)
  push_cast
  ring

private def row3Le (a b : Row3Triple) : Prop :=
  row3Diag100 b < row3Diag100 a ∨ row3Diag100 a = row3Diag100 b ∧
    (a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 ≤ b.2.2))

private instance (a b : Row3Triple) : Decidable (row3Le a b) := by
  unfold row3Le
  infer_instance

private theorem row3Le_iff (a b : Row3Triple) :
    row3Le a b ↔ class52PivotLE (windowRow 2).gamma1 (windowRow 2).gamma2
      (toIndex a) (toIndex b) := by
  have hLt : row3Diag100 b < row3Diag100 a ↔
      rationalStencilDiagonal 1 1 (toIndex b) < rationalStencilDiagonal 1 1 (toIndex a) := by
    rw [← Int.cast_lt (R := ℚ), row3Diag100_cast, row3Diag100_cast,
      mul_lt_mul_iff_right₀ (by norm_num : (0 : ℚ) < 100)]
  have hEq : row3Diag100 a = row3Diag100 b ↔
      rationalStencilDiagonal 1 1 (toIndex a) = rationalStencilDiagonal 1 1 (toIndex b) := by
    rw [← Int.cast_inj (α := ℚ), row3Diag100_cast, row3Diag100_cast,
      mul_right_inj' (by norm_num : (100 : ℚ) ≠ 0)]
  unfold row3Le
  rw [hLt,hEq,class52PivotLE_iff,row3Gamma1,row3Gamma2]
  rfl

private theorem row3Leading_mem_pool (a : Row3Triple) (ha : a ∈ row3Leading) :
    a ∈ row3Pool := by
  have h : row3Leading.all (fun a => decide (a ∈ row3Pool)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) a ha)

private theorem row3Leading_before_pool (a b : Row3Triple)
    (ha : a ∈ row3Leading) (hb : b ∈ row3Pool) (hNot : b ∉ row3Leading) : row3Le a b := by
  have h : row3Leading.all (fun a => row3Pool.all fun b =>
      decide (b ∈ row3Leading ∨ row3Le a b)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp ((List.all_eq_true.mp h) a ha) b hb)).resolve_left hNot

private theorem row3Order_hasPrefix :
    ∃ rest : List Index,
      class52OrderedLabels (windowRow 2).gamma1 (windowRow 2).gamma2 (windowRow 2).indices =
        row3Leading.map toIndex ++ rest := by
  let R := class52PivotLE (windowRow 2).gamma1 (windowRow 2).gamma2
  let L := class52OrderedLabels (windowRow 2).gamma1 (windowRow 2).gamma2 (windowRow 2).indices
  let A := row3Leading.map toIndex
  let F := L.filter fun q => decide (q ∉ A)
  have hMem (q : Index) : q ∈ A → q ∈ L := by
    intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact (mem_class52OrderedLabels (windowRow 2).gamma1 (windowRow 2).gamma2
      (windowRow 2).indices (toIndex a)).mpr ((row3Pool_mem a).mp (row3Leading_mem_pool a ha))
  have hFilter (q : Index) : q ∈ F ↔ q ∈ L ∧ q ∉ A := by
    simp [F]
  have hCross (q s : Index) (hq : q ∈ A) (hs : s ∈ F) : R q s := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨b,rfl⟩ := toIndex_surjective s
    obtain ⟨hb,hbA⟩ := (hFilter _).mp hs
    have hb' := (row3Pool_mem b).mpr
      ((mem_class52OrderedLabels (windowRow 2).gamma1 (windowRow 2).gamma2
        (windowRow 2).indices (toIndex b)).mp hb)
    exact (row3Le_iff a b).mp (row3Leading_before_pool a b ha hb'
      (fun hb => hbA (List.mem_map.mpr ⟨b,hb,rfl⟩)))
  have hNoL : L.Nodup := class52OrderedLabels_nodup _ _ _
  have hNoA : A.Nodup := by decide +kernel
  have hNoF : F.Nodup := hNoL.filter _
  have hNo : (A ++ F).Nodup := List.nodup_append.mpr
    ⟨hNoA,hNoF,fun q hq s hs hEq => by
      subst s
      exact ((hFilter _).mp hs).2 hq⟩
  have hLp : L.Pairwise R := Finset.pairwise_sort _ _
  have hAp : A.Pairwise R := by decide +kernel
  have hFp : F.Pairwise R := hLp.sublist List.filter_sublist
  have hP : (A ++ F).Pairwise R := List.pairwise_append.mpr ⟨hAp,hFp,fun a ha b hb => hCross a b ha hb⟩
  have hSame : L.Perm (A ++ F) := by
    apply (List.perm_ext_iff_of_nodup hNoL hNo).mpr
    intro q
    rw [List.mem_append,hFilter]
    constructor
    · intro hm
      by_cases hq : q ∈ A
      · exact Or.inl hq
      · exact Or.inr ⟨hm,hq⟩
    · exact fun h => h.elim (hMem q) And.left
  exact ⟨F,hSame.eq_of_pairwise' hLp hP⟩

/-- The three literal labels used by the smallest panel's first mixed
Schur correction, in the precise source order. -/
def row3LeadingLabel : Fin 3 → Index := ![g (-7) (-3) (-2), g 7 2 1, g (-6) (-3) (-2)]

theorem row3PanelLabel_eq_leading (i : Fin 3) :
    panelLabel (windowRow 2) i = row3LeadingLabel i := by
  obtain ⟨rest,h⟩ := row3Order_hasPrefix
  change ((class52OrderedLabels (windowRow 2).gamma1 (windowRow 2).gamma2
    (windowRow 2).indices).toArray[i.val]?).getD 0 = _
  rw [h,List.getElem?_toArray]
  fin_cases i <;> rfl

theorem row3Leading_size : 3 ≤ (windowRow 2).indices.card := by
  obtain ⟨rest,h⟩ := row3Order_hasPrefix
  rw [← class52OrderedLabels_length (windowRow 2).gamma1 (windowRow 2).gamma2, h]
  simp [row3Leading]

end PeriodicAcoustic.Class52