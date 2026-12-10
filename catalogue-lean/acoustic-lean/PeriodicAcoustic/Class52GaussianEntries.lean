import PeriodicAcoustic.Class52FiniteMatrix
import PeriodicAcoustic.Class52IndexGeometry

/-! Executable integer stencil data and exact rational entries of the
50-scaled Hermitian comparisons. -/

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class52

open Class49

/-- Each Gaussian integer is represented by its real and imaginary components. -/
def gaussianSquareStencil : Fin 5 → List (Index × (ℤ × ℤ)) :=
  ![[(0,(1,0)),(g 2 0 1,(1,0))],
    [(0,(1,0)),(g 0 1 0,(-1,0))],
    [(0,(1,0)),(g 0 1 1,(-1,0))],
    [(0,(1,0)),(g 0 1 0,(-1,0)),(g 1 1 0,(1,0)),(g 1 2 0,(-1,0))],
    [(0,(1,0)),(g 0 1 0,(-1,0)),(g 1 1 1,(0,-1)),(g 1 2 1,(0,1))]]

/-- Reinterpret the executable Gaussian amplitudes in the physical matrix. -/
noncomputable def complexOfGaussian (a : ℤ × ℤ) : ℂ := ⟨a.1,a.2⟩

theorem gaussianSquareStencil_complex (j : Fin 5) :
    (gaussianSquareStencil j).map (fun p => (p.1,complexOfGaussian p.2)) = squareStencil j := by
  have h₁ : complexOfGaussian (1,0) = 1 := by apply Complex.ext <;> norm_num [complexOfGaussian]
  have h₂ : complexOfGaussian (-1,0) = -1 := by apply Complex.ext <;> norm_num [complexOfGaussian]
  have h₃ : complexOfGaussian (0,1) = Complex.I := by apply Complex.ext <;> norm_num [complexOfGaussian]
  have h₄ : complexOfGaussian (0,-1) = -Complex.I := by apply Complex.ext <;> norm_num [complexOfGaussian]
  fin_cases j <;> simp [gaussianSquareStencil,squareStencil,h₁,h₂,h₃,h₄]

/-- The offsets at which a given input label reaches an output of the stencil. -/
def gaussianOutputsFrom (L : List (Index × (ℤ × ℤ))) (r : Index) : Finset Index :=
  (L.map fun p => r+p.1).toFinset

/-- All outputs reached by one of the finite input labels. -/
def gaussianReached (L : List (Index × (ℤ × ℤ))) (F : Finset Index) : Finset Index :=
  F.biUnion (gaussianOutputsFrom L)

/-- Exact output retention, with zero axial inputs omitted. -/
def gaussianRetained (L : List (Index × (ℤ × ℤ))) (F : Finset Index) (l : Index) : Bool :=
  L.all fun p => decide ((l-p.1) 0 = 0 ∨ l-p.1 ∈ F)

theorem gaussianRetained_iff (j : Fin 5) (F : Finset Index) (l : Index) :
    gaussianRetained (gaussianSquareStencil j) F l = true ↔
      retainStencilOutput (squareStencil j) F l := by
  rw [← gaussianSquareStencil_complex]
  simp only [gaussianRetained,List.all_eq_true,decide_eq_true_eq,retainStencilOutput,
    List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro h q p hp hpq hAxial
    subst q
    exact (h p hp).resolve_left hAxial
  · intro h p hp
    by_cases he : (l-p.1) 0 = 0
    · exact Or.inl he
    · exact Or.inr (h (p.1,complexOfGaussian p.2) p hp rfl he)

theorem gaussianReached_eq (j : Fin 5) (F : Finset Index) :
    gaussianReached (gaussianSquareStencil j) F = reachedStencilOutputs (squareStencil j) F := by
  rw [← gaussianSquareStencil_complex]
  ext l
  simp only [gaussianReached,reachedStencilOutputs,Finset.mem_biUnion,gaussianOutputsFrom,
    List.mem_toFinset,List.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨r,hr,p,hp,rfl⟩
    exact ⟨r,hr,(p.1,complexOfGaussian p.2),⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨r,hr,_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨r,hr,p,hp,rfl⟩

/-- The total Gaussian amplitude from a single input to one output. -/
def gaussianAmplitude (L : List (Index × (ℤ × ℤ))) (r l : Index) : ℤ × ℤ :=
  ((L.map (fun p => if r+p.1 = l then p.2.1 else 0)).sum,
    (L.map (fun p => if r+p.1 = l then p.2.2 else 0)).sum)

private theorem gaussianAmplitude_complex (L : List (Index × (ℤ × ℤ))) (r l : Index) :
    complexOfGaussian (gaussianAmplitude L r l) =
      (L.map fun p => if r+p.1 = l then complexOfGaussian p.2 else 0).sum := by
  induction L with
  | nil => apply Complex.ext <;> simp [complexOfGaussian,gaussianAmplitude]
  | cons p L ih =>
    simp only [List.map_cons,List.sum_cons,gaussianAmplitude] at *
    by_cases h : r+p.1 = l
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,← ih]
      apply Complex.ext <;> simp [complexOfGaussian]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,zero_add,zero_add,zero_add,ih]

/-- A finite matrix column amplitude includes one axial derivative factor. -/
theorem finiteStencilEntry_eq_gaussian (j : Fin 5) (F : Finset Index) (l : Index) (r : F) :
    finiteStencilEntry (squareStencil j) F l r =
      (r.val 0 : ℂ) * complexOfGaussian (gaussianAmplitude (gaussianSquareStencil j) r l) := by
  rw [finiteStencilEntry,finiteStencilRowLinear_apply,gaussianAmplitude_complex,
    ← List.sum_map_mul_left,← gaussianSquareStencil_complex]
  simp only [finiteStencilRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases hp : r.val+p.1 = l
  · have hindex : l-p.1 = r.val := sub_eq_iff_eq_add.mpr hp.symm
    simp only [hp,hindex,Function.comp_apply,ite_true,extendCoefficients,r.property,
      dite_true,Subtype.eta,Pi.single_eq_same,one_mul,mul_comm]
  · have hindex : l-p.1 ≠ r.val := fun h => hp (sub_eq_iff_eq_add.mp h).symm
    by_cases hf : l-p.1 ∈ F
    · have hne : r ≠ (⟨l-p.1,hf⟩ : F) := fun h => hindex (congrArg Subtype.val h).symm
      simp [hp,hf,extendCoefficients,Pi.single_apply,hne.symm,Function.comp_apply]
    · simp [hp,hf,extendCoefficients,Function.comp_apply]

/-- An unreachable amplitude is zero even when offset labels are repeated. -/
theorem gaussianAmplitude_eq_zero_of_not_reached (L : List (Index × (ℤ × ℤ)))
    (r l : Index) (hl : l ∉ gaussianOutputsFrom L r) :
    gaussianAmplitude L r l = (0,0) := by
  unfold gaussianAmplitude
  have hp (p : Index × (ℤ × ℤ)) (hp : p ∈ L) : r+p.1 ≠ l := fun h =>
    hl (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,h⟩))
  apply Prod.ext <;> apply List.sum_eq_zero <;> intro a ha <;>
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha <;> simp [hp p hp']

/-- Exact Gaussian conjugate product, returned in integer components. -/
def gaussianConjProduct (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1*b.1+a.2*b.2,a.1*b.2-a.2*b.1)

theorem complexOfGaussian_conjProduct (a b : ℤ × ℤ) :
    complexOfGaussian (gaussianConjProduct a b) = conj (complexOfGaussian a) * complexOfGaussian b := by
  apply Complex.ext
  · simp [complexOfGaussian,gaussianConjProduct,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  · simp [complexOfGaussian,gaussianConjProduct,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring

/-- Select all reached outputs for the upper comparison, or only full
retained outputs for the lower comparison. -/
def gaussianMatrixOutputs (F : Finset Index) (wholeOnly : Bool) (j : Fin 5) : Finset Index :=
  let L := gaussianSquareStencil j
  (gaussianReached L F).filter fun l => !wholeOnly || gaussianRetained L F l

theorem gaussianMatrixOutputs_upper_eq (F : Finset Index) (j : Fin 5) :
    gaussianMatrixOutputs F false j = reachedStencilOutputs (squareStencil j) F := by
  simp [gaussianMatrixOutputs,gaussianReached_eq]

theorem mem_gaussianMatrixOutputs_lower_iff (F : Finset Index) (j : Fin 5) (l : Index) :
    l ∈ gaussianMatrixOutputs F true j ↔ l ∈ reachedStencilOutputs (squareStencil j) F ∧
      retainStencilOutput (squareStencil j) F l := by
  simp [gaussianMatrixOutputs,gaussianReached_eq,gaussianRetained_iff]

/-- One exact integer contribution to the scaled stencil entries. -/
def scaledGaussianOutputEntry (j : Fin 5) (r s l : Index) : ℤ × ℤ :=
  let L := gaussianSquareStencil j
  let p := gaussianConjProduct (gaussianAmplitude L r l) (gaussianAmplitude L s l)
  let c := (squareWeightNumerator j : ℤ)*(r 0)*(s 0)
  (c*p.1,c*p.2)

private theorem scaledGaussianOutputEntry_cast (j : Fin 5) (F : Finset Index) (r s : F) (l : Index) :
    complexOfGaussian (scaledGaussianOutputEntry j r s l) =
      (50:ℂ) * (((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) *
        inner ℂ (finiteStencilEntry (squareStencil j) F l r)
          (finiteStencilEntry (squareStencil j) F l s) := by
  let L := gaussianSquareStencil j
  let p := gaussianConjProduct (gaussianAmplitude L r l) (gaussianAmplitude L s l)
  let c := (squareWeightNumerator j : ℤ)*(r.val 0)*(s.val 0)
  have hscale : complexOfGaussian (c*p.1,c*p.2) = (c:ℂ) * complexOfGaussian p := by
    apply Complex.ext <;> simp [complexOfGaussian,Complex.mul_re,Complex.mul_im]
  change complexOfGaussian (c*p.1,c*p.2) = _
  rw [hscale, complexOfGaussian_conjProduct, finiteStencilEntry_eq_gaussian,
    finiteStencilEntry_eq_gaussian, RCLike.inner_apply', map_mul, map_intCast]
  simp only [c,Int.cast_mul,Int.cast_natCast,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  ring

private def initialOutputSet (F : Finset Index) (wholeOnly : Bool) (j : Fin 5) (r s : Index) :
    Finset Index :=
  let L := gaussianSquareStencil j
  (gaussianOutputsFrom L r ∩ gaussianOutputsFrom L s).filter
    fun l => !wholeOnly || gaussianRetained L F l

private theorem initialOutputSet_subset (F : Finset Index) (wholeOnly : Bool)
    (j : Fin 5) (r : F) (s : Index) :
    initialOutputSet F wholeOnly j r s ⊆ gaussianMatrixOutputs F wholeOnly j := by
  intro l hl
  rcases Finset.mem_filter.mp hl with ⟨hr,hq⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨r,r.property,(Finset.mem_inter.mp hr).1⟩,hq⟩

private theorem scaledGaussianOutside_zero (F : Finset Index) (wholeOnly : Bool)
    (j : Fin 5) (r s l : Index) (hl : l ∈ gaussianMatrixOutputs F wholeOnly j)
    (hnot : l ∉ initialOutputSet F wholeOnly j r s) :
    scaledGaussianOutputEntry j r s l = (0,0) := by
  have hw := (Finset.mem_filter.mp hl).2
  by_cases hr : l ∈ gaussianOutputsFrom (gaussianSquareStencil j) r
  · have hs : l ∉ gaussianOutputsFrom (gaussianSquareStencil j) s :=
      fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hr,h⟩,hw⟩)
    simp [scaledGaussianOutputEntry,gaussianAmplitude_eq_zero_of_not_reached _ _ _ hs,
      gaussianConjProduct]
  · simp [scaledGaussianOutputEntry,gaussianAmplitude_eq_zero_of_not_reached _ _ _ hr,
      gaussianConjProduct]

/-- An exact initial entry of the 50-scaled comparison, as a pair of
rationals. Each stencil needs at most its outputs from one input label. -/
def scaledGaussianMatrixEntry (γ₁ γ₂ e : ℚ) (F : Finset Index) (wholeOnly : Bool)
    (r s : Index) : ℚ × ℚ :=
  ((if r = s then 50*(rationalStencilDiagonal γ₁ γ₂ r-e) else 0) +
    ((∑ j : Fin 5, ∑ l ∈ initialOutputSet F wholeOnly j r s,
      (scaledGaussianOutputEntry j r s l).1 : ℤ) : ℚ),
    ((∑ j : Fin 5, ∑ l ∈ initialOutputSet F wholeOnly j r s,
      (scaledGaussianOutputEntry j r s l).2 : ℤ) : ℚ))

/-- Exact executable initial entries for either of the physical comparisons. -/
theorem scaledGaussianMatrixEntry_cast (γ₁ γ₂ e : ℚ) (F : Finset Index) (wholeOnly : Bool)
    (r s : F) :
    let a := scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly r s
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = (50:ℂ) *
      finiteStencilMatrix γ₁ γ₂ e F (gaussianMatrixOutputs F wholeOnly) r s := by
  let O := gaussianMatrixOutputs F wholeOnly
  let Q := initialOutputSet F wholeOnly
  have hsum (j : Fin 5) (projection : ℤ × ℤ → ℤ) (hp : projection (0,0) = 0) :
      (∑ l ∈ Q j r s, projection (scaledGaussianOutputEntry j r s l)) =
        ∑ l ∈ O j, projection (scaledGaussianOutputEntry j r s l) := by
    apply Finset.sum_subset (initialOutputSet_subset F wholeOnly j r s)
    intro l hl hnot
    rw [scaledGaussianOutside_zero F wholeOnly j r s l hl hnot,hp]
  have hentry (j : Fin 5) (l : Index) :
      (50:ℂ) * ((((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) *
        inner ℂ (finiteStencilEntry (squareStencil j) F l r)
          (finiteStencilEntry (squareStencil j) F l s)) =
        complexOfGaussian (scaledGaussianOutputEntry j r s l) := by
    rw [scaledGaussianOutputEntry_cast,mul_assoc]
  have hdiag :
      (((if (r:Index) = (s:Index) then 50*(rationalStencilDiagonal γ₁ γ₂ r-e) else 0 : ℚ) : ℝ) : ℂ) =
        (50 : ℂ) * (Matrix.diagonal (fun t : F =>
          ((physicalStencilDiagonal γ₁ γ₂ t - (e : ℝ) : ℝ) : ℂ))) r s := by
    by_cases h : r = s
    · subst s
      simp [rationalStencilDiagonal_cast]
    · simp [h,show (r:Index) ≠ (s:Index) from fun he => h (Subtype.ext he)]
  let a := scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly r s
  let d : ℚ := if (r:Index) = (s:Index) then 50*(rationalStencilDiagonal γ₁ γ₂ r-e) else 0
  have hRe : a.1 = d + (((∑ j : Fin 5, ∑ l ∈ O j,
      (scaledGaussianOutputEntry j r s l).1) : ℤ) : ℚ) := by
    change d + (((∑ j : Fin 5, ∑ l ∈ Q j r s,
      (scaledGaussianOutputEntry j r s l).1) : ℤ) : ℚ) = _
    rw [Finset.sum_congr rfl (fun j _ => hsum j Prod.fst rfl)]
  have hIm : a.2 = (((∑ j : Fin 5, ∑ l ∈ O j,
      (scaledGaussianOutputEntry j r s l).2) : ℤ) : ℚ) := by
    change (((∑ j : Fin 5, ∑ l ∈ Q j r s,
      (scaledGaussianOutputEntry j r s l).2) : ℤ) : ℚ) = _
    rw [Finset.sum_congr rfl (fun j _ => hsum j Prod.snd rfl)]
  change (⟨(a.1:ℝ),(a.2:ℝ)⟩ : ℂ) = (50:ℂ) * finiteStencilMatrix γ₁ γ₂ e F O r s
  rw [hRe,hIm]
  simp only [finiteStencilMatrix,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.gram_apply,smul_eq_mul,mul_add,Finset.mul_sum,hentry]
  rw [← hdiag]
  apply Complex.ext <;> simp [complexOfGaussian,Complex.add_re,Complex.add_im,Complex.re_sum,
    Complex.im_sum]
  norm_cast
  simp [d]

/-- Outside the same-stencil difference graph the shifted entry is exactly
zero. Sparse assembly may therefore enumerate only that finite support. -/
theorem scaledGaussianMatrixEntry_eq_zero_of_not_difference (γ₁ γ₂ e : ℚ)
    (F : Finset Index) (wholeOnly : Bool) (r s : Index)
    (hne : r ≠ s) (hd : s-r ∉ class52StencilDifferences) :
    scaledGaussianMatrixEntry γ₁ γ₂ e F wholeOnly r s = (0,0) := by
  have hOffset (j : Fin 5) (p : Index × (ℤ × ℤ)) (hp : p ∈ gaussianSquareStencil j) :
      p.1 ∈ squareStencilOffsets j := by
    rw [squareStencilOffsets_eq,← gaussianSquareStencil_complex]
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(p.1,complexOfGaussian p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩)
  have hQ (j : Fin 5) : initialOutputSet F wholeOnly j r s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have h := Finset.mem_inter.mp (Finset.mem_filter.mp hl).1
    have hr : l ∈ ((gaussianSquareStencil j).map (fun p => r+p.1)).toFinset := h.1
    have hs : l ∈ ((gaussianSquareStencil j).map (fun p => s+p.1)).toFinset := h.2
    obtain ⟨p,hp,hpl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    obtain ⟨q,hq,hql⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    have hv : p.1-q.1 = s-r := by
      calc
        _ = (r+p.1)-(r+q.1) := by abel
        _ = _ := by rw [hpl,← hql]; abel
    exact hd ((mem_class52StencilDifferences_iff _).mpr
      ⟨j,p.1,hOffset j p hp,q.1,hOffset j q hq,hv⟩)
  simp [scaledGaussianMatrixEntry,hne,hQ]

end PeriodicAcoustic.Class52
