import PeriodicAcoustic.Class97GraphLiteralMean
import PeriodicAcoustic.Class97GraphLiteralCorners
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Tactic.Tauto

/-! The actual Fourier support hull and its extreme points. -/

noncomputable section

open Set
open scoped Matrix

namespace PeriodicAcoustic.Class97

/-- Integer cross-sections of the paper's parallelogram prism. -/
def graphLiteralHullBounds (n : Index) : Prop :=
  -1 ≤ n 0 ∧ n 0 ≤ 1 ∧ -11 ≤ 2*n 1-n 0 ∧ 2*n 1-n 0 ≤ 11 ∧ -2 ≤ n 2 ∧ n 2 ≤ 2

/-- The eight corners of the literal hull in original Fourier coordinates. -/
def graphLiteralHullCorner (n : Index) : Prop :=
  ((n 0 = -1 ∧ (n 1 = -6 ∨ n 1 = 5)) ∨ (n 0 = 1 ∧ (n 1 = -5 ∨ n 1 = 6))) ∧
    (n 2 = -2 ∨ n 2 = 2)

/-- The coordinate description agrees with the eight explicit labels
used in the integral reflection classifier. -/
theorem graphLiteralHullCorner_iff_mem_list (n : Index) :
    graphLiteralHullCorner n ↔ n ∈
      ({![-1,-6,-2], ![-1,-6,2], ![-1,5,-2], ![-1,5,2],
        ![1,-5,-2], ![1,-5,2], ![1,6,-2], ![1,6,2]} : Finset Index) := by
  have h (a b c : ℤ) : n = (![a,b,c] : Index) ↔ n 0 = a ∧ n 1 = b ∧ n 2 = c := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  simp only [Finset.mem_insert, Finset.mem_singleton, h, graphLiteralHullCorner]
  tauto

private theorem labelCoordinates (n : Index) : (Fin.cases (n 0) (![n 1,n 2] : Fin 2 → ℤ)) = n := by
  funext i
  fin_cases i <;> rfl

/-- Every nonzero physical Fourier coefficient lies inside the prism. -/
theorem graphLiteralCoefficientMatrix_support_bounds (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (n : Index) (hne : graphLiteralCoefficientMatrix r n ≠ 0) : graphLiteralHullBounds n := by
  let a := n 0
  let k := n 1
  let l := n 2
  have hm : Fin.cases a (![k,l] : Fin 2 → ℤ) = n := labelCoordinates n
  rw [← hm] at hne
  change -1 ≤ a ∧ a ≤ 1 ∧ -11 ≤ 2*k-a ∧ 2*k-a ≤ 11 ∧ -2 ≤ l ∧ l ≤ 2
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
    by_contra ha
    push Not at ha
    apply hne
    ext i j
    exact graphLiteralFourierCoeff_zero_other r hrSmall a ![k,l] i j ha.2.1 ha.2.2 ha.1
  rcases ha with ha|ha|ha
  · rw [ha] at hne ⊢
    have h : ¬ ((-k < -5 ∨ 6 < -k) ∨ (-l < -2 ∨ 2 < -l)) := by
      intro h
      apply hne
      rw [graphLiteralCoefficientMatrix_negative r hr hrSmall,
        graphPositiveFullAngularCoeff_zero_outside hrC h]
      ext i j
      simp
    omega
  · rw [ha] at hne ⊢
    have h : ¬ ((k < -5 ∨ 5 < k) ∨ (l < -2 ∨ 2 < l)) := by
      intro h
      apply hne
      ext i j
      exact graphLiteralFourierCoeff_zero_outside r hr hrSmall k l i j h
    omega
  · rw [ha] at hne ⊢
    have h : ¬ ((k < -5 ∨ 6 < k) ∨ (l < -2 ∨ 2 < l)) := by
      intro h
      apply hne
      rw [graphLiteralCoefficientMatrix_positive r hr hrSmall,
        graphPositiveFullAngularCoeff_zero_outside hrC h]
    omega

/-- All paper corners are actual support points with full matrix rank. -/
theorem graphLiteralHullCorner_det_ne_zero (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (n : Index) (h : graphLiteralHullCorner n) : (graphLiteralCoefficientMatrix r n).det ≠ 0 := by
  let a := n 0
  let k := n 1
  let l := n 2
  have hm : Fin.cases a (![k,l] : Fin 2 → ℤ) = n := labelCoordinates n
  rw [← hm]
  change ((a = -1 ∧ (k = -6 ∨ k = 5)) ∨ (a = 1 ∧ (k = -5 ∨ k = 6))) ∧
    (l = -2 ∨ l = 2) at h
  rcases h with ⟨⟨ha, hk⟩|⟨ha,hk⟩, hl⟩
  · rw [ha]
    exact graphLiteralCoefficientMatrix_negative_corner r hr hrSmall hk hl
  · rw [ha]
    exact graphLiteralCoefficientMatrix_positive_corner r hr hrSmall hk hl

/-- The actual nonzero matrix Fourier coefficients, cast into the real
label space where convex hulls are taken. -/
def graphLiteralRealSupport (r : ℝ) : Set (Fin 3 → ℝ) :=
  (fun n : Index => fun i => (n i : ℝ)) '' {n | graphLiteralCoefficientMatrix r n ≠ 0}

/-- Straighten the parallelogram by the real linear chart
(t,s,l) ↦ (t,2s-t,l). -/
def graphLiteralHullChart : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0, 2*x 1-x 0, x 2]
  invFun y := ![y 0, (y 1+y 0)/2, y 2]
  left_inv x := by
    funext i
    fin_cases i <;> simp
  right_inv y := by
    funext i
    fin_cases i <;> simp
    ring
  map_add' x y := by
    funext i
    fin_cases i <;> simp
    ring
  map_smul' a x := by
    funext i
    fin_cases i <;> simp
    ring

def graphLiteralHullLower : Fin 3 → ℝ := ![-1,-11,-2]
def graphLiteralHullUpper : Fin 3 → ℝ := ![1,11,2]

private theorem graphLiteralHull_box_order : graphLiteralHullLower ≤ graphLiteralHullUpper := by
  intro i
  fin_cases i <;> norm_num [graphLiteralHullLower, graphLiteralHullUpper, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

/-- Standard coordinates of the eight vertices. -/
def graphLiteralHullBoxCorners : Set (Fin 3 → ℝ) :=
  Set.univ.pi (fun i => {graphLiteralHullLower i, graphLiteralHullUpper i})

private theorem graphLiteralHull_box_convexHull :
    convexHull ℝ graphLiteralHullBoxCorners = Icc graphLiteralHullLower graphLiteralHullUpper := by
  rw [graphLiteralHullBoxCorners, convexHull_pi]
  have he (i : Fin 3) :
      convexHull ℝ ({graphLiteralHullLower i, graphLiteralHullUpper i} : Set ℝ) =
        Icc (graphLiteralHullLower i) (graphLiteralHullUpper i) := by
    rw [convexHull_pair, segment_eq_Icc (graphLiteralHull_box_order i)]
  simp only [he]
  ext x
  simp only [Set.mem_univ_pi, Set.mem_Icc, Pi.le_def, forall_and]

/-- The actual Fourier support in the straightened chart lies in the
closed box with the paper's edge lengths. -/
theorem graphLiteralHull_chart_support_subset (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1) :
    graphLiteralHullChart '' graphLiteralRealSupport r ⊆ Icc graphLiteralHullLower graphLiteralHullUpper := by
  rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
  have hb := graphLiteralCoefficientMatrix_support_bounds r hr hrSmall n hn
  rcases hb with ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
  constructor <;> intro i <;> fin_cases i
  · change (-1 : ℝ) ≤ (n 0 : ℝ)
    exact_mod_cast h₀
  · change (-11 : ℝ) ≤ 2*(n 1 : ℝ)-(n 0 : ℝ)
    exact_mod_cast h₂
  · change (-2 : ℝ) ≤ (n 2 : ℝ)
    exact_mod_cast h₄
  · change (n 0 : ℝ) ≤ 1
    exact_mod_cast h₁
  · change 2*(n 1 : ℝ)-(n 0 : ℝ) ≤ 11
    exact_mod_cast h₃
  · change (n 2 : ℝ) ≤ 2
    exact_mod_cast h₅

/-- An integer label is a paper corner exactly when its chart image has
three endpoint coordinates. -/
theorem graphLiteralHull_corner_iff_chart (n : Index) :
    graphLiteralHullCorner n ↔ graphLiteralHullChart (fun i => (n i : ℝ)) ∈ graphLiteralHullBoxCorners := by
  let x := graphLiteralHullChart (fun i => (n i : ℝ))
  have hCorners : x ∈ graphLiteralHullBoxCorners ↔
      (x 0 = -1 ∨ x 0 = 1) ∧ (x 1 = -11 ∨ x 1 = 11) ∧ (x 2 = -2 ∨ x 2 = 2) := by
    simp only [graphLiteralHullBoxCorners, Set.mem_univ_pi, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  change _ ↔ x ∈ graphLiteralHullBoxCorners
  rw [hCorners]
  have h₀ : (x 0 = -1 ∨ x 0 = 1) ↔ (n 0 = -1 ∨ n 0 = 1) := by
    change ((n 0 : ℝ) = -1 ∨ (n 0 : ℝ) = 1) ↔ _
    exact_mod_cast Iff.rfl
  have h₁ : (x 1 = -11 ∨ x 1 = 11) ↔ (2*n 1-n 0 = -11 ∨ 2*n 1-n 0 = 11) := by
    change (2*(n 1 : ℝ)-(n 0 : ℝ) = -11 ∨ 2*(n 1 : ℝ)-(n 0 : ℝ) = 11) ↔ _
    exact_mod_cast Iff.rfl
  have h₂ : (x 2 = -2 ∨ x 2 = 2) ↔ (n 2 = -2 ∨ n 2 = 2) := by
    change ((n 2 : ℝ) = -2 ∨ (n 2 : ℝ) = 2) ↔ _
    exact_mod_cast Iff.rfl
  rw [h₀, h₁, h₂]
  unfold graphLiteralHullCorner
  omega

private theorem graphLiteralHull_corners_of_box (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1) :
    graphLiteralHullBoxCorners ⊆ graphLiteralHullChart '' graphLiteralRealSupport r := by
  intro x hx
  have h : ∀ i : Fin 3, x i = graphLiteralHullLower i ∨ x i = graphLiteralHullUpper i := by
    simpa only [graphLiteralHullBoxCorners, Set.mem_univ_pi, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hx
  have h₀ : x 0 = -1 ∨ x 0 = 1 := h 0
  have h₁ : x 1 = -11 ∨ x 1 = 11 := h 1
  have h₂ : x 2 = -2 ∨ x 2 = 2 := h 2
  have hPair : ∃ (a k : ℤ), (a : ℝ) = x 0 ∧ 2*(k : ℝ)-(a : ℝ) = x 1 := by
    rcases h₀ with h₀|h₀ <;> rcases h₁ with h₁|h₁
    · exact ⟨-1, -6, by norm_num [h₀], by norm_num [h₁]⟩
    · exact ⟨-1, 5, by norm_num [h₀], by norm_num [h₁]⟩
    · exact ⟨1, -5, by norm_num [h₀], by norm_num [h₁]⟩
    · exact ⟨1, 6, by norm_num [h₀], by norm_num [h₁]⟩
  have hLast : ∃ l : ℤ, (l : ℝ) = x 2 := by
    rcases h₂ with h₂|h₂
    · exact ⟨-2, by norm_num [h₂]⟩
    · exact ⟨2, by norm_num [h₂]⟩
  obtain ⟨a,k,ha,hk⟩ := hPair
  obtain ⟨l,hl⟩ := hLast
  let n : Index := ![a,k,l]
  let q : Fin 3 → ℝ := fun i => (n i : ℝ)
  have hChart : graphLiteralHullChart q = x := by
    funext i
    fin_cases i
    · exact ha
    · exact hk
    · exact hl
  have hn : graphLiteralHullCorner n := by
    apply (graphLiteralHull_corner_iff_chart n).2
    change graphLiteralHullChart q ∈ graphLiteralHullBoxCorners
    rw [hChart]
    exact hx
  have hne : graphLiteralCoefficientMatrix r n ≠ 0 := by
    intro h
    exact graphLiteralHullCorner_det_ne_zero r hr hrSmall n hn (by simp [h])
  exact ⟨q, ⟨n, hne, rfl⟩, hChart⟩

private theorem graphLiteralHull_box_pi :
    Icc graphLiteralHullLower graphLiteralHullUpper =
      Set.univ.pi (fun i => Icc (graphLiteralHullLower i) (graphLiteralHullUpper i)) := by
  ext x
  simp only [Set.mem_univ_pi, Set.mem_Icc, Pi.le_def, forall_and]

/-- The actual Fourier support has precisely the claimed convex hull. -/
theorem graphLiteralHull_chart_convexHull (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1) :
    graphLiteralHullChart '' convexHull ℝ (graphLiteralRealSupport r) =
      Icc graphLiteralHullLower graphLiteralHullUpper := by
  change graphLiteralHullChart.toLinearMap '' convexHull ℝ (graphLiteralRealSupport r) = _
  rw [LinearMap.image_convexHull]
  apply Set.Subset.antisymm
  · apply convexHull_min (graphLiteralHull_chart_support_subset r hr hrSmall)
    rw [graphLiteralHull_box_pi]
    exact convex_pi (fun _ _ => convex_Icc _ _)
  · rw [← graphLiteralHull_box_convexHull]
    exact convexHull_mono (graphLiteralHull_corners_of_box r hr hrSmall)

private theorem graphLiteralHull_box_extreme :
    (Icc graphLiteralHullLower graphLiteralHullUpper).extremePoints ℝ = graphLiteralHullBoxCorners := by
  rw [graphLiteralHull_box_pi, extremePoints_pi, graphLiteralHullBoxCorners]
  have he (i : Fin 3) : (Icc (graphLiteralHullLower i) (graphLiteralHullUpper i)).extremePoints ℝ =
      {graphLiteralHullLower i, graphLiteralHullUpper i} :=
    Set.extremePoints_Icc (graphLiteralHull_box_order i)
  simp only [he]

/-- The chart carries the actual support hull's extreme points to the
eight box vertices. -/
theorem graphLiteralHull_chart_extremePoints (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1) :
    graphLiteralHullChart '' (convexHull ℝ (graphLiteralRealSupport r)).extremePoints ℝ =
      graphLiteralHullBoxCorners := by
  rw [image_extremePoints, graphLiteralHull_chart_convexHull r hr hrSmall, graphLiteralHull_box_extreme]

/-- The affine reflection argument can work directly with the eight
physical integer labels, identified here with the exact extreme points. -/
theorem graphLiteralHull_extremePoint_iff_corner (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (n : Index) :
    (fun i => (n i : ℝ)) ∈ (convexHull ℝ (graphLiteralRealSupport r)).extremePoints ℝ ↔
      graphLiteralHullCorner n := by
  rw [graphLiteralHull_corner_iff_chart, ← graphLiteralHull_chart_extremePoints r hr hrSmall]
  exact graphLiteralHullChart.injective.mem_set_image.symm

theorem graphLiteralHull_map_corner (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (hT : T '' graphLiteralRealSupport r = graphLiteralRealSupport r)
    (n m : Index) (hmap : T (fun i => (n i : ℝ)) = (fun i => (m i : ℝ)))
    (hn : graphLiteralHullCorner n) : graphLiteralHullCorner m := by
  let K := convexHull ℝ (graphLiteralRealSupport r)
  have hh : T '' K = K := by
    change T.toLinearMap '' convexHull ℝ (graphLiteralRealSupport r) = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (T '' graphLiteralRealSupport r) = K
    rw [hT]
  have he : T '' K.extremePoints ℝ = K.extremePoints ℝ := by
    rw [image_extremePoints, hh]
  apply (graphLiteralHull_extremePoint_iff_corner r hr hrSmall m).1
  rw [← he]
  exact ⟨_, (graphLiteralHull_extremePoint_iff_corner r hr hrSmall n).2 hn, hmap⟩

end PeriodicAcoustic.Class97
