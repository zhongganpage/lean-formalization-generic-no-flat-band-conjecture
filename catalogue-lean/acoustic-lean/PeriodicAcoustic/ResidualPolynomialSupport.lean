import PeriodicAcoustic.ResidualPolynomialTest
import PeriodicAcoustic.DirectionNoFlat
import PeriodicAcoustic.GenericMeanPath
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! Noncancellation at the extreme Fourier rows of an exact phase-polynomial
trial. The finite support argument applies to any integral domain. -/

noncomputable section

open MvPolynomial
open scoped BigOperators ComplexConjugate Pointwise

namespace PeriodicAcoustic

namespace ResidualPolynomialSupport

section Extreme

variable {G R : Type*} [AddCommGroup G] [DecidableEq G] [Ring R]

omit [DecidableEq G] in
/-- With unique maxima in the hop and trial supports, the extreme output
row contains only the indicated product. The hop coefficient can depend
on both the displacement and the input mode. -/
theorem extreme_row_eq_single (H F : Finset G) (height : G →+ ℤ) (c : G → G → R) (v : G → R)
    {g m : G} (hm : m ∈ F)
    (hgmax : ∀ h ∈ H, height h ≤ height g)
    (hmmax : ∀ j ∈ F, j ≠ m → height j < height m)
    (hzero : ∀ h j, h ∉ H → c h j = 0) :
    (∑ j ∈ F, c ((g+m)-j) j * v j) = c g m * v m := by
  rw [Finset.sum_eq_single_of_mem m hm, add_sub_cancel_right]
  intro j hj hjm
  have hout : (g+m)-j ∉ H := by
    intro h
    have hb := hgmax ((g+m)-j) h
    rw [map_sub,map_add] at hb
    exact (hmmax j hj hjm).not_ge (by omega)
  rw [hzero _ _ hout,zero_mul]

omit [DecidableEq G] in
/-- If the hop support contains two distinct indices, the output has two
distinct nonzero extreme rows whenever an additive height separates both
finite supports and each listed hop and trial coefficient is nonzero. -/
theorem exists_two_nonzero_rows [NoZeroDivisors R] (H F : Finset G) (height : G →+ ℤ)
    (hheightH : Set.InjOn height (H : Set G)) (hheightF : Set.InjOn height (F : Set G))
    (hH : ∃ g ∈ H, ∃ h ∈ H, g ≠ h) (hF : F.Nonempty)
    (c : G → G → R) (v : G → R) (hzero : ∀ h j, h ∉ H → c h j = 0)
    (hhops : ∀ h ∈ H, ∀ j ∈ F, c h j ≠ 0) (htrial : ∀ j ∈ F, v j ≠ 0) :
    ∃ x y : G, x ≠ y ∧ (∑ j ∈ F, c (x-j) j * v j) ≠ 0 ∧
      (∑ j ∈ F, c (y-j) j * v j) ≠ 0 := by
  obtain ⟨u,hu,w,hw,huw⟩ := hH
  obtain ⟨g,hg,hgmax⟩ := H.exists_max_image height ⟨u,hu⟩
  obtain ⟨m,hm,hmmax⟩ := F.exists_max_image height hF
  obtain ⟨g',hg',hgmin⟩ := H.exists_min_image height ⟨u,hu⟩
  obtain ⟨m',hm',hmmin⟩ := F.exists_min_image height hF
  have hmstrict (j : G) (hj : j ∈ F) (hj' : j ≠ m) : height j < height m :=
    lt_of_le_of_ne (hmmax j hj) (fun he => hj' (hheightF hj hm he))
  have hmstrict' (j : G) (hj : j ∈ F) (hj' : j ≠ m') : (-height) j < (-height) m' := by
    change -(height j) < -(height m')
    exact neg_lt_neg (lt_of_le_of_ne (hmmin j hj) (fun he => hj' (hheightF hj hm' he.symm)))
  have hgmin' (j : G) (hj : j ∈ H) : (-height) j ≤ (-height) g' :=
    neg_le_neg (hgmin j hj)
  have hglt : height g' < height g := by
    apply lt_of_le_of_ne (hgmin g hg)
    intro he
    have hu' : height u = height g := le_antisymm (hgmax u hu) (he.symm.trans_le (hgmin u hu))
    have hw' : height w = height g := le_antisymm (hgmax w hw) (he.symm.trans_le (hgmin w hw))
    exact huw (hheightH hu hw (hu'.trans hw'.symm))
  have hout : g+m ≠ g'+m' := by
    intro h
    have h' := congrArg height h
    rw [map_add,map_add] at h'
    have hmle := hmmax m' hm'
    omega
  refine ⟨g+m,g'+m',hout,?_,?_⟩
  · rw [extreme_row_eq_single H F height c v hm hgmax hmstrict hzero]
    exact mul_ne_zero (hhops g hg m hm) (htrial m hm)
  · rw [extreme_row_eq_single H F (-height) c v hm' hgmin' hmstrict' hzero]
    exact mul_ne_zero (hhops g' hg' m' hm') (htrial m' hm')

end Extreme

private def heightPolynomial (x : Index) : Polynomial ℤ :=
  Polynomial.C (x 0) + Polynomial.C (x 1) * Polynomial.X + Polynomial.C (x 2) * Polynomial.X^2

private theorem heightPolynomial_injective : Function.Injective heightPolynomial := by
  intro x y he
  have hc (z : ℤ) (n : ℕ) : (z : Polynomial ℤ).coeff n = if n=0 then z else 0 := by
    have hz : (z : Polynomial ℤ) = Polynomial.C z := by simp
    rw [hz,Polynomial.coeff_C]
  funext i
  fin_cases i
  · simpa [heightPolynomial,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hc] using
      congrArg (fun p : Polynomial ℤ => p.coeff 0) he
  · simpa [heightPolynomial,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hc] using
      congrArg (fun p : Polynomial ℤ => p.coeff 1) he
  · simpa [heightPolynomial,Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hc] using
      congrArg (fun p : Polynomial ℤ => p.coeff 2) he

/-- The explicit family of integral directions with coefficients `(1,t,t²)`
contains one that separates any prescribed finite set of Fourier labels. -/
theorem exists_injective_additive_height (S : Finset Index) : ∃ h : Index →+ ℤ, Set.InjOn h (S : Set Index) := by
  classical
  let forbidden : Finset ℤ := S.biUnion (fun x => S.biUnion fun y => (heightPolynomial x - heightPolynomial y).roots.toFinset)
  obtain ⟨t,_,ht⟩ := ((Set.infinite_univ : (Set.univ : Set ℤ).Infinite).sdiff forbidden.finite_toSet).nonempty
  let h : Index →+ ℤ := {
    toFun := fun x => x 0 + x 1*t + x 2*t^2
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Pi.add_apply]
      ring }
  refine ⟨h,?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hp : heightPolynomial x - heightPolynomial y ≠ 0 := sub_ne_zero.mpr fun he => hne (heightPolynomial_injective he)
  change x 0 + x 1*t + x 2*t^2 = y 0 + y 1*t + y 2*t^2 at hxy
  have he : Polynomial.eval t (heightPolynomial x - heightPolynomial y) = 0 := by
    simpa [heightPolynomial] using sub_eq_zero.mpr hxy
  exact ht (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr ⟨y,hy,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he)⟩⟩)

section SupportFunction

variable {R : Type*} [Ring R] [NoZeroDivisors R]

/-- For any real additive height the maximum over possible output rows
is attained at a nonzero row. On tied maximal faces, a secondary integral
height chooses unique maximizers without changing the primary maximum. -/
theorem exists_nonzero_maximal_row (H F : Finset Index) (hH : H.Nonempty) (hF : F.Nonempty)
    (height : Index →+ ℝ) (c : Index → Index → R) (v : Index → R)
    (hzero : ∀ g j, g ∉ H → c g j = 0)
    (hhops : ∀ g ∈ H, ∀ j ∈ F, c g j ≠ 0) (htrial : ∀ j ∈ F, v j ≠ 0) :
    ∃ row : Index, (∑ j ∈ F, c (row-j) j*v j) ≠ 0 ∧ ∀ g ∈ H, ∀ m ∈ F, height (g+m) ≤ height row := by
  classical
  obtain ⟨g₀,hg₀,hgmax⟩ := H.exists_max_image height hH
  obtain ⟨m₀,hm₀,hmmax⟩ := F.exists_max_image height hF
  let G := H.filter fun g => height g = height g₀
  let J := F.filter fun m => height m = height m₀
  obtain ⟨b,hb⟩ := exists_injective_additive_height (H ∪ F)
  obtain ⟨g,hg,hg'⟩ := G.exists_max_image b ⟨g₀,Finset.mem_filter.mpr ⟨hg₀,rfl⟩⟩
  obtain ⟨m,hm,hm'⟩ := J.exists_max_image b ⟨m₀,Finset.mem_filter.mpr ⟨hm₀,rfl⟩⟩
  have hgH : g ∈ H := (Finset.mem_filter.mp hg).1
  have hmF : m ∈ F := (Finset.mem_filter.mp hm).1
  have hgh : height g = height g₀ := (Finset.mem_filter.mp hg).2
  have hmh : height m = height m₀ := (Finset.mem_filter.mp hm).2
  refine ⟨g+m,?_,?_⟩
  · have hs : (∑ j ∈ F, c ((g+m)-j) j*v j) = c g m*v m := by
      rw [Finset.sum_eq_single_of_mem m hmF,add_sub_cancel_right]
      intro j hj hjne
      let x := (g+m)-j
      have hx : x ∉ H := by
        intro hxH
        have h₁ := hgmax x hxH
        have h₂ := hmmax j hj
        have h₃ : height x = height g + height m - height j := by simp only [x,map_sub,map_add]
        have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hxH,by linarith only [h₁,h₂,h₃,hgh,hmh]⟩
        have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨hj,by linarith only [h₁,h₂,h₃,hgh,hmh]⟩
        have h₄ := hg' x hxG
        have h₅ : b j < b m := lt_of_le_of_ne (hm' j hjJ) (fun h => hjne
          (hb (Finset.mem_union_right H hj) (Finset.mem_union_right H hmF) h))
        simp only [x,map_sub,map_add] at h₄
        omega
      rw [hzero _ _ hx,zero_mul]
    rw [hs]
    exact mul_ne_zero (hhops g hgH m hmF) (htrial m hmF)
  · intro u hu w hw
    rw [map_add,map_add,hgh,hmh]
    exact add_le_add (hgmax u hu) (hmmax w hw)

/-- The normalized spatial labels viewed as real coordinate vectors. -/
def spatialIndexEmbedding : Index →+ Phase where
  toFun n i := n i
  map_zero' := by ext i; simp
  map_add' n m := by ext i; simp

set_option maxHeartbeats 2400000 in
/-- The convex hull of nonzero output rows is the Minkowski sum of the
convex hulls of the hop and nonzero input supports. Coefficients may vary
with both displacement and input label, as long as no listed hop vanishes. -/
theorem convexHull_nonzero_rows_eq_add (H F : Finset Index) (hH : H.Nonempty) (hF : F.Nonempty)
    (c : Index → Index → R) (v : Index → R) (hzero : ∀ g j, g ∉ H → c g j = 0)
    (hhops : ∀ g ∈ H, ∀ j ∈ F, c g j ≠ 0) (htrial : ∀ j ∈ F, v j ≠ 0) :
    convexHull ℝ (spatialIndexEmbedding '' {m | (∑ j ∈ F, c (m-j) j*v j) ≠ 0}) =
      convexHull ℝ (spatialIndexEmbedding '' (H : Set Index)) +
      convexHull ℝ (spatialIndexEmbedding '' (F : Set Index)) := by
  classical
  let S : Set Index := {m | (∑ j ∈ F, c (m-j) j*v j) ≠ 0}
  let C := convexHull ℝ (spatialIndexEmbedding '' S)
  let E := spatialIndexEmbedding '' (H : Set Index) + spatialIndexEmbedding '' (F : Set Index)
  have hS : S ⊆ (H : Set Index) + (F : Set Index) := by
    intro m hm
    by_contra hx
    apply hm
    apply Finset.sum_eq_zero
    intro j hj
    have hout : m-j ∉ H := fun hh => hx (Set.mem_add.mpr ⟨m-j,hh,j,hj,sub_add_cancel _ _⟩)
    rw [hzero _ _ hout,zero_mul]
  have hSfin : S.Finite := (H.finite_toSet.add F.finite_toSet).subset hS
  have hCE : spatialIndexEmbedding '' S ⊆ E := by
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨g,hg,j,hj,rfl⟩ := Set.mem_add.mp (hS hm)
    exact Set.mem_add.mpr ⟨_,⟨g,hg,rfl⟩,_,⟨j,hj,rfl⟩,(map_add spatialIndexEmbedding g j).symm⟩
  rw [← convexHull_add]
  change C = convexHull ℝ E
  refine (convexHull_mono hCE).antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
  intro x hx
  by_contra hnot
  have hCclosed : IsClosed C := (Set.Finite.isCompact_convexHull ℝ (hSfin.image spatialIndexEmbedding)).isClosed
  obtain ⟨f,r,hfr,hrf⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hCclosed hnot
  let height := f.toLinearMap.toAddMonoidHom.comp spatialIndexEmbedding
  obtain ⟨m,hm,hmax⟩ := exists_nonzero_maximal_row H F hH hF height c v hzero hhops htrial
  obtain ⟨_,⟨g,hg,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩ := Set.mem_add.mp hx
  have hbound : f (spatialIndexEmbedding g + spatialIndexEmbedding j) ≤ f (spatialIndexEmbedding m) := by
    rw [← map_add spatialIndexEmbedding]
    exact hmax g hg j hj
  have hm' : spatialIndexEmbedding m ∈ C := subset_convexHull ℝ _ ⟨m,hm,rfl⟩
  exact hrf.not_ge (hbound.trans (hfr _ hm').le)

end SupportFunction

end ResidualPolynomialSupport

/-- Shift the exact phase-polynomial matrix by its constant energy diagonal. -/
def TrigTensor.shiftedEntryPolynomial (A : TrigTensor) (s : ℝ) (m n : Index) : ResidualPhasePolynomial :=
  A.normalizedEntryPolynomial m n - MvPolynomial.C (if m=n then (s : ℂ) else 0)

theorem TrigTensor.eval_shiftedEntryPolynomial (A : TrigTensor) (s : ℝ) (m n : Index) (q : Phase) :
    phasePolynomialEval q (A.shiftedEntryPolynomial s m n) =
      A.normalizedEntry q m n - (if m=n then (s : ℂ) else 0) := by
  unfold shiftedEntryPolynomial phasePolynomialEval
  rw [map_sub,MvPolynomial.eval_C]
  exact congrArg (fun x : ℂ => x - (if m=n then (s : ℂ) else 0)) (A.eval_normalizedEntryPolynomial q m n)

set_option maxHeartbeats 1200000 in
/-- The mixed second phase difference is precisely the polarization of the
quadratic leading part. The constant energy shift and the terms of degree
at most one cancel identically. -/
theorem TrigTensor.shiftedEntryPolynomial_mixed_difference (A : TrigTensor) (s : ℝ) (m n : Index) (q r : Phase) :
    phasePolynomialEval (q+r) (A.shiftedEntryPolynomial s m n) -
      phasePolynomialEval q (A.shiftedEntryPolynomial s m n) -
      phasePolynomialEval r (A.shiftedEntryPolynomial s m n) +
      phasePolynomialEval 0 (A.shiftedEntryPolynomial s m n) =
      ∑ i, ∑ j, ((q i : ℂ)*A.coefficient (m-n) i j*(r j : ℂ) +
        (r i : ℂ)*A.coefficient (m-n) i j*(q j : ℂ)) := by
  let entry (u : Phase) (i j : Fin 3) : ℂ := (normalizedMomentum u m i : ℂ)*A.coefficient (m-n) i j*
    (normalizedMomentum u n j : ℂ)
  calc
    _ = (∑ i, ∑ j, entry (q+r) i j) - (∑ i, ∑ j, entry q i j) - (∑ i, ∑ j, entry r i j) +
      (∑ i, ∑ j, entry 0 i j) := by
        simp only [A.eval_shiftedEntryPolynomial,normalizedEntry,entry]
        ring
    _ = ∑ i, ∑ j, (entry (q+r) i j-entry q i j-entry r i j+entry 0 i j) := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [entry,normalizedMomentum,Pi.add_apply,Pi.zero_apply,Complex.ofReal_add,Complex.ofReal_zero]
      ring

private def unitPhase (i : Fin 3) : Phase := fun j => if j=i then 1 else 0

/-- A nonzero symmetric Fourier coefficient gives a nonzero polynomial
hop. This follows from the mixed difference at two coordinate phases,
which reads twice the corresponding coefficient. -/
theorem TrigTensor.shiftedEntryPolynomial_ne_zero_of_effective (A : TrigTensor) (s : ℝ) (m n : Index)
    (h : m-n ∈ A.effectiveFrequencies) : A.shiftedEntryPolynomial s m n ≠ 0 := by
  obtain ⟨i,j,hij⟩ := (A.mem_effectiveFrequencies (m-n)).mp h
  intro hz
  have hd := A.shiftedEntryPolynomial_mixed_difference s m n (unitPhase i) (unitPhase j)
  have he (q : Phase) : phasePolynomialEval q (A.shiftedEntryPolynomial s m n) = 0 := by
    rw [hz,phasePolynomialEval,map_zero]
  simp only [he,sub_self,zero_add,Finset.sum_add_distrib] at hd
  have hpair : (0 : ℂ) = A.coefficient (m-n) i j + A.coefficient (m-n) j i := by
    simpa [unitPhase,apply_ite,ite_mul,mul_ite] using hd
  rw [A.coefficient_symmetric (m-n) j i] at hpair
  apply hij
  linear_combination -hpair / 2

/-- The exact support of the shifted polynomial hops. A nonzero energy
may contribute the displacement zero even if its kinetic coefficient
is absent. -/
def TrigTensor.shiftedPolynomialHops (A : TrigTensor) (s : ℝ) : Finset Index :=
  if s = 0 then A.effectiveFrequencies else insert 0 A.effectiveFrequencies

theorem TrigTensor.mem_shiftedPolynomialHops_iff (A : TrigTensor) (s : ℝ) (g : Index) :
    g ∈ A.shiftedPolynomialHops s ↔ g ∈ A.effectiveFrequencies ∨ g=0 ∧ s≠0 := by
  classical
  by_cases hs : s=0 <;> simp [TrigTensor.shiftedPolynomialHops,hs,or_comm]

private theorem shiftedEntryPolynomial_eq_neg_diagonal_of_not_effective (A : TrigTensor) (s : ℝ) (m n : Index)
    (h : m-n ∉ A.effectiveFrequencies) : A.shiftedEntryPolynomial s m n =
      -MvPolynomial.C (if m=n then (s : ℂ) else 0) := by
  classical
  have hz (i j : Fin 3) : A.coefficient (m-n) i j = 0 := by
    by_contra hn
    exact h ((A.mem_effectiveFrequencies _).mpr ⟨i,j,hn⟩)
  simp [TrigTensor.shiftedEntryPolynomial,TrigTensor.normalizedEntryPolynomial,hz]

theorem TrigTensor.shiftedEntryPolynomial_ne_zero_iff (A : TrigTensor) (s : ℝ) (m n : Index) :
    A.shiftedEntryPolynomial s m n ≠ 0 ↔ m-n ∈ A.shiftedPolynomialHops s := by
  rw [A.mem_shiftedPolynomialHops_iff]
  by_cases h : m-n ∈ A.effectiveFrequencies
  · simp [h,A.shiftedEntryPolynomial_ne_zero_of_effective s m n h]
  · rw [shiftedEntryPolynomial_eq_neg_diagonal_of_not_effective A s m n h]
    simp only [h,false_or,sub_eq_zero,ne_eq,neg_eq_zero,
      map_eq_zero_iff (MvPolynomial.C : ℂ →+* ResidualPhasePolynomial) (MvPolynomial.C_injective (Fin 3) ℂ)]
    by_cases hm : m=n <;> simp [hm]

set_option maxHeartbeats 1800000 in
/-- For a nonconstant tensor in the sense of an actual nonzero nonconstant
Fourier coefficient, no nonzero finitely supported polynomial trial can
produce a single Fourier row. The argument works in any integral domain
containing the phase-polynomial ring, in particular its fraction field. -/
theorem TrigTensor.no_exact_single_shiftedPolynomial_row (A : TrigTensor) (s : ℝ)
    (hvar : ∃ g : Index, g ≠ 0 ∧ g ∈ A.effectiveFrequencies)
    {R : Type*} [CommRing R] [IsDomain R] (φ : ResidualPhasePolynomial →+* R) (hφ : Function.Injective φ)
    (F : Finset Index) (v : Index → R) (n : Index) (p : R) (hp : p ≠ 0) :
    ¬ ∀ m : Index, (∑ j ∈ F, φ (A.shiftedEntryPolynomial s m j) * v j) = if m=n then p else 0 := by
  classical
  intro he
  let J := F.filter fun j => v j ≠ 0
  let H := A.shiftedPolynomialHops s
  have hsum (m : Index) : (∑ j ∈ F, φ (A.shiftedEntryPolynomial s m j)*v j) =
      ∑ j ∈ J, φ (A.shiftedEntryPolynomial s m j)*v j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hJ
    have hv : v j = 0 := by
      by_contra hv
      exact hJ (Finset.mem_filter.mpr ⟨hj,hv⟩)
    rw [hv,mul_zero]
  have hJ : J.Nonempty := by
    by_contra! hEmpty
    have hn := (hsum n).symm.trans (he n)
    rw [hEmpty,Finset.sum_empty,ite_eq_left rfl] at hn
    exact hp hn.symm
  obtain ⟨g,hg₀,hg⟩ := hvar
  obtain ⟨i,j,hij⟩ := (A.mem_effectiveFrequencies g).mp hg
  have hgn : -g ∈ A.effectiveFrequencies := (A.mem_effectiveFrequencies _).mpr
    ⟨i,j,by rw [A.coefficient_neg]; exact (map_ne_zero (starRingEnd ℂ)).mpr hij⟩
  have hgneg : g ≠ -g := by
    intro h
    apply hg₀
    funext i
    have hi := congrFun h i
    change g i = -(g i) at hi
    change g i = 0
    omega
  have hH : ∃ u ∈ H, ∃ w ∈ H, u ≠ w := ⟨g,(A.mem_shiftedPolynomialHops_iff s g).mpr (Or.inl hg),
    -g,(A.mem_shiftedPolynomialHops_iff s (-g)).mpr (Or.inl hgn),hgneg⟩
  obtain ⟨height,hheight⟩ := ResidualPolynomialSupport.exists_injective_additive_height (H ∪ J)
  let c (g j : Index) := φ (A.shiftedEntryPolynomial s (g+j) j)
  have hc (g j : Index) : c g j ≠ 0 ↔ g ∈ H := by
    rw [show c g j ≠ 0 ↔ A.shiftedEntryPolynomial s (g+j) j ≠ 0 from
      map_ne_zero_iff φ hφ, A.shiftedEntryPolynomial_ne_zero_iff,add_sub_cancel_right]
  obtain ⟨x,y,hxy,hx,hy⟩ := ResidualPolynomialSupport.exists_two_nonzero_rows H J height
    (hheight.mono (fun _ h => Finset.mem_union_left _ h)) (hheight.mono (fun _ h => Finset.mem_union_right _ h))
    hH hJ c v (fun g j h => not_not.mp (fun hc' => h ((hc g j).mp hc')))
    (fun g hg j _ => (hc g j).mpr hg) (fun j hj => (Finset.mem_filter.mp hj).2)
  have hs (m : Index) : (∑ j ∈ J, c (m-j) j*v j) = if m=n then p else 0 := by
    simp only [c,sub_add_cancel]
    exact (hsum m).symm.trans (he m)
  have hxn : x=n := by by_contra h; exact hx ((hs x).trans (ite_eq_right h))
  have hyn : y=n := by by_contra h; exact hy ((hs y).trans (ite_eq_right h))
  exact hxy (hxn.trans hyn.symm)

/-- The same obstruction holds for finitely supported rational functions
of the phase variables. -/
theorem TrigTensor.no_exact_single_shifted_rationalFunction_row (A : TrigTensor) (s : ℝ)
    (hvar : ∃ g : Index, g ≠ 0 ∧ g ∈ A.effectiveFrequencies)
    (F : Finset Index) (v : Index → FractionRing ResidualPhasePolynomial) (n : Index)
    (p : FractionRing ResidualPhasePolynomial) (hp : p ≠ 0) :
    ¬ ∀ m : Index,
      (∑ j ∈ F, algebraMap ResidualPhasePolynomial (FractionRing ResidualPhasePolynomial)
        (A.shiftedEntryPolynomial s m j) * v j) = if m=n then p else 0 :=
  A.no_exact_single_shiftedPolynomial_row s hvar _ (IsFractionRing.injective _ _) F v n p hp

section PhysicalSupport

open UnitAddTorus
attribute [local instance] circleHaarMeasureSpace

/-- Positive ellipticity forces the exact zero Fourier coefficient into
the kinetic support, so a shift of the energy adds no new displacement. -/
theorem TrigTensor.zero_mem_effectiveFrequencies_of_elliptic (A : TrigTensor) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A.field a) : 0 ∈ A.effectiveFrequencies := by
  have hm := A.meanMatrix_elliptic hell (0 : Cell) (unitPhase 0)
  have h : a ≤ A.meanMatrix 0 0 := by simpa [unitPhase,ite_mul,mul_ite] using hm
  refine (A.mem_effectiveFrequencies 0).mpr ⟨0,0,?_⟩
  rw [A.coefficient_zero_eq_meanMatrix]
  exact_mod_cast (ne_of_gt (ha.trans_le h))

/-- The exact unbounded phase-polynomial column action has the expected
Newton support of Fourier labels, over either the polynomial ring or its
fraction field. The finite set `F` lists the nonzero trial coefficients. -/
theorem TrigTensor.convexHull_shiftedPolynomial_rows_eq_add (A : TrigTensor) (s : ℝ) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A.field a)
    {R : Type*} [CommRing R] [IsDomain R] (φ : ResidualPhasePolynomial →+* R) (hφ : Function.Injective φ)
    (F : Finset Index) (hF : F.Nonempty) (v : Index → R) (hv : ∀ j ∈ F, v j ≠ 0) :
    convexHull ℝ (ResidualPolynomialSupport.spatialIndexEmbedding ''
      {m | (∑ j ∈ F, φ (A.shiftedEntryPolynomial s m j)*v j) ≠ 0}) =
      convexHull ℝ (ResidualPolynomialSupport.spatialIndexEmbedding '' (A.effectiveFrequencies : Set Index)) +
      convexHull ℝ (ResidualPolynomialSupport.spatialIndexEmbedding '' (F : Set Index)) := by
  have h0 := A.zero_mem_effectiveFrequencies_of_elliptic ha hell
  have hH : A.shiftedPolynomialHops s = A.effectiveFrequencies := by
    by_cases hs : s=0 <;> simp [TrigTensor.shiftedPolynomialHops,hs,Finset.insert_eq_of_mem h0]
  let c (g j : Index) := φ (A.shiftedEntryPolynomial s (g+j) j)
  have hc (g j : Index) : c g j ≠ 0 ↔ g ∈ A.effectiveFrequencies := by
    rw [show c g j ≠ 0 ↔ A.shiftedEntryPolynomial s (g+j) j ≠ 0 from map_ne_zero_iff φ hφ,
      A.shiftedEntryPolynomial_ne_zero_iff,add_sub_cancel_right,hH]
  simpa only [c,sub_add_cancel] using ResidualPolynomialSupport.convexHull_nonzero_rows_eq_add
    A.effectiveFrequencies F ⟨0,h0⟩ hF c v
    (fun g j hg => not_not.mp (fun hc' => hg ((hc g j).mp hc')))
    (fun g hg j _ => (hc g j).mpr hg) hv

end PhysicalSupport

end PeriodicAcoustic
