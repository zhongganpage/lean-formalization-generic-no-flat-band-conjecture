import PeriodicAcoustic.Class55DominantRetention

/-! Exact rational initial entries for the Class 55 hybrid lower
comparison, with the source's scale factor 50. -/

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class52

private def hybridInitialOutputs (F G : Finset Index) (j : Fin 5) (r s : Index) : Finset Index :=
  let L := gaussianSquareStencil j
  let B := if j = 0 then G else F
  (gaussianOutputsFrom L r ∩ gaussianOutputsFrom L s).filter fun l => gaussianRetained L B l = true

/-- An exact initial entry of the hybrid lower matrix, in the source's
50-scaled units and as rational real and imaginary parts. -/
def scaledGaussianHybridEntry (γ₁ γ₂ e : ℚ) (F G : Finset Index) (r s : Index) : ℚ × ℚ :=
  ((if r = s then 50*(rationalStencilDiagonal γ₁ γ₂ r-e) else 0) +
    ((∑ j : Fin 5, ∑ l ∈ hybridInitialOutputs F G j r s,
      (scaledGaussianOutputEntry j r s l).1 : ℤ) : ℚ),
    ((∑ j : Fin 5, ∑ l ∈ hybridInitialOutputs F G j r s,
      (scaledGaussianOutputEntry j r s l).2 : ℤ) : ℚ))

private theorem hybridInitialOutputs_subset (F G : Finset Index) (j : Fin 5) (r s : Index)
    (hr : r 0 ≠ 0) :
    hybridInitialOutputs F G j r s ⊆ dominantRetainedOutputs F G j := by
  intro l hl
  let L := gaussianSquareStencil j
  let B := if j = 0 then G else F
  have hx : l ∈ gaussianOutputsFrom L r ∩ gaussianOutputsFrom L s :=
    (Finset.mem_filter.mp hl).1
  have hKeep : gaussianRetained L B l = true := (Finset.mem_filter.mp hl).2
  have hrReach := (Finset.mem_inter.mp hx).1
  have hrHit : l ∈ ((L.map fun p => r+p.1).toFinset) := hrReach
  obtain ⟨p,hp,hpl⟩ := List.mem_map.mp (List.mem_toFinset.mp hrHit)
  have hindex : l-p.1 = r := sub_eq_iff_eq_add.mpr hpl.symm
  have hpC : (p.1,complexOfGaussian p.2) ∈ squareStencil j := by
    rw [← gaussianSquareStencil_complex]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have hRet := (gaussianRetained_iff j B l).mp hKeep
  have hrB : r ∈ B := by
    have h := hRet (p.1,complexOfGaussian p.2) hpC (by simpa only [hindex] using hr)
    simpa only [hindex] using h
  change l ∈ gaussianMatrixOutputs B true j
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨r,hrB,hrReach⟩,by simpa using hKeep⟩

private theorem hybridOutputEntry_zero_of_not_selected
    (F G : Finset Index) (j : Fin 5) (r s l : Index)
    (hl : l ∈ dominantRetainedOutputs F G j) (hn : l ∉ hybridInitialOutputs F G j r s) :
    scaledGaussianOutputEntry j r s l = (0,0) := by
  let L := gaussianSquareStencil j
  let B := if j = 0 then G else F
  have hKeep : gaussianRetained L B l = true := by
    have h : l ∈ gaussianMatrixOutputs B true j := hl
    simpa using (Finset.mem_filter.mp h).2
  by_cases hr : l ∈ gaussianOutputsFrom L r
  · have hs : l ∉ gaussianOutputsFrom L s :=
      fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hr,h⟩,hKeep⟩)
    have hz := gaussianAmplitude_eq_zero_of_not_reached (gaussianSquareStencil j) s l hs
    simp [scaledGaussianOutputEntry,hz,gaussianConjProduct]
  · have hz := gaussianAmplitude_eq_zero_of_not_reached (gaussianSquareStencil j) r l hr
    simp [scaledGaussianOutputEntry,hz,gaussianConjProduct]

private theorem scaledGaussianHybridOutput_cast (j : Fin 5) (G : Finset Index) (r s : G) (l : Index) :
    complexOfGaussian (scaledGaussianOutputEntry j r s l) =
      (50:ℂ) * (((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) *
        inner ℂ (finiteStencilEntry (squareStencil j) G l r)
          (finiteStencilEntry (squareStencil j) G l s) := by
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

/-- Exact connection from the executable hybrid initializer to the
physical lower comparison matrix used in Class 55. -/
theorem scaledGaussianHybridEntry_cast (γ₁ γ₂ e : ℚ) (F G : Finset Index) (r s : G)
    (hr : r.val 0 ≠ 0) :
    let a := scaledGaussianHybridEntry γ₁ γ₂ e F G r s
    (⟨(a.1 : ℝ),(a.2 : ℝ)⟩ : ℂ) = (50:ℂ) *
      dominantExtendedLowerMatrix γ₁ γ₂ e F G r s := by
  let O := dominantRetainedOutputs F G
  let Q := hybridInitialOutputs F G
  have hsum (j : Fin 5) (projection : ℤ × ℤ → ℤ) (hp : projection (0,0) = 0) :
      (∑ l ∈ Q j r s, projection (scaledGaussianOutputEntry j r s l)) =
        ∑ l ∈ O j, projection (scaledGaussianOutputEntry j r s l) := by
    apply Finset.sum_subset (hybridInitialOutputs_subset F G j r s hr)
    intro l hl hnot
    rw [hybridOutputEntry_zero_of_not_selected F G j r s l hl hnot,hp]
  have hentry (j : Fin 5) (l : Index) :
      (50:ℂ) * ((((squareWeightNumerator j : ℝ)/50 : ℝ) : ℂ) *
        inner ℂ (finiteStencilEntry (squareStencil j) G l r)
          (finiteStencilEntry (squareStencil j) G l s)) =
        complexOfGaussian (scaledGaussianOutputEntry j r s l) := by
    rw [scaledGaussianHybridOutput_cast,mul_assoc]
  have hdiag :
      (((if (r:Index) = (s:Index) then 50*(rationalStencilDiagonal γ₁ γ₂ r-e) else 0 : ℚ) : ℝ) : ℂ) =
        (50 : ℂ) * (Matrix.diagonal (fun t : G =>
          ((physicalStencilDiagonal γ₁ γ₂ t - (e : ℝ) : ℝ) : ℂ))) r s := by
    by_cases h : r = s
    · subst s
      simp [rationalStencilDiagonal_cast]
    · simp [h,show (r:Index) ≠ (s:Index) from fun he => h (Subtype.ext he)]
  let a := scaledGaussianHybridEntry γ₁ γ₂ e F G r s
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
  change (⟨(a.1:ℝ),(a.2:ℝ)⟩ : ℂ) = (50:ℂ) * finiteStencilMatrix γ₁ γ₂ e G O r s
  rw [hRe,hIm]
  simp only [finiteStencilMatrix,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.gram_apply,smul_eq_mul,mul_add,Finset.mul_sum,hentry]
  rw [← hdiag]
  apply Complex.ext <;> simp [complexOfGaussian,Complex.add_re,Complex.add_im,Complex.re_sum,
    Complex.im_sum]
  norm_cast
  simp [d]

/-- The hybrid retaining rule introduces no additional stencil
differences in the initial graph. -/
theorem scaledGaussianHybridEntry_eq_zero_of_not_difference (γ₁ γ₂ e : ℚ)
    (F G : Finset Index) (r s : Index) (hne : r ≠ s) (hd : s-r ∉ class52StencilDifferences) :
    scaledGaussianHybridEntry γ₁ γ₂ e F G r s = (0,0) := by
  have hOffset (j : Fin 5) (p : Index × (ℤ × ℤ)) (hp : p ∈ gaussianSquareStencil j) :
      p.1 ∈ squareStencilOffsets j := by
    rw [squareStencilOffsets_eq,← gaussianSquareStencil_complex]
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨(p.1,complexOfGaussian p.2),List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩)
  have hQ (j : Fin 5) : hybridInitialOutputs F G j r s = ∅ := by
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
  simp [scaledGaussianHybridEntry,hne,hQ]

end PeriodicAcoustic.Class52
