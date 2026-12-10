import PeriodicAcoustic.Class47LocalPhysicalSchur
import PeriodicAcoustic.Class47StationaryPivot
import Mathlib.Analysis.Asymptotics.Lemmas

/-! First derivatives of the actual physical Schur compression. -/

noncomputable section

open Asymptotics Filter Set
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class47

open Class43

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A symmetric central pencil with closed range is boundedly
invertible on the orthogonal complement of its kernel. -/
theorem centralSchurExterior_isUnit
    (T : H →L[ℂ] H) (hSym : T.toLinearMap.IsSymmetric)
    (hclosed : IsClosed (T.range : Set H)) :
    let K := T.ker
    let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
    let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
    IsUnit (Kᗮ.orthogonalProjectionOnto.comp (T.comp Kᗮ.subtypeL)) := by
  let K := T.ker
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let R := Kᗮ.orthogonalProjectionOnto
  let D := R.comp (T.comp Kᗮ.subtypeL)
  have hsa : IsSelfAdjoint T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSym
  have hrange : T.range = Kᗮ := by
    have h := T.orthogonal_ker
    rw [← ContinuousLinearMap.star_eq_adjoint,hsa.star_eq] at h
    rw [hclosed.submodule_topologicalClosure_eq] at h
    exact h.symm
  have hImage (x : H) : T x ∈ Kᗮ := hrange ▸ LinearMap.mem_range_self T.toLinearMap x
  have hD (x : Kᗮ) : (D x : H) = T x := by
    exact congrArg Subtype.val (Kᗮ.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hImage x⟩)
  change IsUnit D
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    have hTx : T (x : H) = 0 := by rw [← hD x,show D x = 0 from hx]; rfl
    exact (Submodule.disjoint_def.mp K.orthogonal_disjoint) _ hTx x.property
  · intro y
    have hy : (y : H) ∈ T.range := hrange.ge y.property
    obtain ⟨v,hv⟩ := hy
    refine ⟨R v,Subtype.ext ?_⟩
    rw [hD]
    have hL : T (K.starProjection v) = 0 := K.starProjection_apply_mem v
    have hSplit := congrArg T (K.starProjection_add_starProjection_orthogonal v)
    rw [map_add,hL,zero_add] at hSplit
    exact hSplit.trans hv

private theorem analytic_vanish_linear_bound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) :
    ∃ C ≥ 0, ∀ᶠ s : ℝ in 𝓝 0, ‖f s‖ ≤ C*|s| := by
  obtain ⟨p,hp⟩ := hf
  have h := hp.isBigO_sub_partialSum_pow 1
  have h₁ : ∀ s : ℝ, p.partialSum 1 s = f 0 := by
    intro s
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_one]
    exact hp.coeff_zero _
  simp only [zero_add,h₁,h₀,sub_zero,pow_one] at h
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  refine ⟨max C 0,le_max_right _ _,hC.mono fun s hs => ?_⟩
  rw [Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- At a reducing point the derivative of any inner product of the true
Schur compression is the corresponding inner product of the original
pencil derivative. -/
theorem hasDerivAt_centralSchurCompression_inner
    (P : ℝ × ℝ → H →L[ℂ] H) (line : ℝ → ℝ × ℝ) (hline : line 0 = (0,0))
    (hAnalytic : AnalyticAt ℝ (P ∘ line) 0)
    (hSym : (P (0,0)).toLinearMap.IsSymmetric)
    (hClosed : IsClosed ((P (0,0)).range : Set H))
    (P' : H →L[ℂ] H) (hP : HasDerivAt (P ∘ line) P' 0)
    (u v : (P (0,0)).ker) :
    HasDerivAt (fun s => inner ℂ v (centralSchurCompression P (line s) u))
      (inner ℂ (v:H) (P' (u:H))) 0 := by
  let T := P (0,0)
  let K := T.ker
  let : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let L := K.orthogonalProjectionOnto
  let R := Kᗮ.orthogonalProjectionOnto
  let U (s : ℝ) := L.comp ((P (line s)).comp K.subtypeL)
  let B (s : ℝ) := L.comp ((P (line s)).comp Kᗮ.subtypeL)
  let C (s : ℝ) := R.comp ((P (line s)).comp K.subtypeL)
  let D (s : ℝ) := R.comp ((P (line s)).comp Kᗮ.subtypeL)
  have hB := Schur.analyticAt_comp (analyticAt_const (v := L))
    (Schur.analyticAt_comp hAnalytic (analyticAt_const (v := Kᗮ.subtypeL)))
  have hC := Schur.analyticAt_comp (analyticAt_const (v := R))
    (Schur.analyticAt_comp hAnalytic (analyticAt_const (v := K.subtypeL)))
  have hD := Schur.analyticAt_comp (analyticAt_const (v := R))
    (Schur.analyticAt_comp hAnalytic (analyticAt_const (v := Kᗮ.subtypeL)))
  have hC₀ : C 0 = 0 := by
    ext x : 1
    change R (P (line 0) (x:H)) = 0
    rw [hline,show P (0,0) x = 0 from x.property,map_zero]
  have hB₀ : B 0 = 0 := by
    ext y : 1
    change L (P (line 0) (y:H)) = 0
    rw [hline]
    apply K.orthogonalProjectionOnto_apply_of_mem_orthogonal
    rw [Submodule.mem_orthogonal']
    intro x hx
    have h := hSym (y : H) x
    change inner ℂ (T y) x = inner ℂ (y:H) (T x) at h
    rwa [show T x = 0 from hx,inner_zero_right] at h
  have hUnit : IsUnit (D 0) := by
    change IsUnit (R.comp ((P (line 0)).comp Kᗮ.subtypeL))
    rw [hline]
    exact centralSchurExterior_isUnit T hSym hClosed
  let I (s : ℝ) := Ring.inverse (D s)
  have hI : AnalyticAt ℝ I 0 :=
    ((analyticOnNhd_inverse (𝕜 := ℝ) (A := Kᗮ →L[ℂ] Kᗮ)) _ hUnit).comp hD
  obtain ⟨a,ha,hBa⟩ := analytic_vanish_linear_bound hB hB₀
  obtain ⟨d,hd,hCd⟩ := analytic_vanish_linear_bound hC hC₀
  have hIo : I =O[𝓝 0] (fun _ : ℝ => (1:ℝ)) := by
    obtain ⟨p,hp⟩ := hI
    simpa only [zero_add,FormalMultilinearSeries.partialSum,Finset.range_zero,Finset.sum_empty,
      sub_zero,pow_zero] using hp.isBigO_sub_partialSum_pow 0
  obtain ⟨R₁,hI₁⟩ := isBigO_iff.mp hIo
  let R₀ := max R₁ 0
  have hR₀ : 0 ≤ R₀ := le_max_right _ _
  have hIb : ∀ᶠ s : ℝ in 𝓝 0, ‖I s‖ ≤ R₀ := by
    simpa only [norm_one,mul_one] using hI₁.mono fun s hs =>
      hs.trans (mul_le_mul_of_nonneg_right (le_max_left R₁ 0) (norm_nonneg (1:ℝ)))
  let g (s : ℝ) := inner ℂ v (B s (I s (C s u)))
  have hg : g =O[𝓝 0] (fun s : ℝ => s^2) := by
    refine isBigO_iff.mpr ⟨‖v‖*(a*(R₀*(d*‖u‖))),?_⟩
    filter_upwards [hBa,hCd,hIb] with s hBs hCs hIs
    calc
      ‖g s‖ ≤ ‖v‖*(‖B s‖*(‖I s‖*(‖C s‖*‖u‖))) := by
        have hCu := (C s).le_opNorm u
        have hIC := ((I s).le_opNorm (C s u)).trans
          (mul_le_mul_of_nonneg_left hCu (norm_nonneg _))
        have hBIC := ((B s).le_opNorm (I s (C s u))).trans
          (mul_le_mul_of_nonneg_left hIC (norm_nonneg _))
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hBIC (norm_nonneg _))
      _ ≤ ‖v‖*((a*|s|)*(R₀*((d*|s|)*‖u‖))) := by
        change ‖B s‖ ≤ a*|s| at hBs
        change ‖C s‖ ≤ d*|s| at hCs
        gcongr
      _ = ‖v‖*(a*(R₀*(d*‖u‖)))*‖s^2‖ := by
        rw [Real.norm_eq_abs,abs_pow]
        ring
  have hg₀ : g 0 = 0 := by simp only [g,hC₀,zero_apply,map_zero,inner_zero_right]
  have hgD : HasDerivAt g 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [hg₀,sub_zero,smul_zero] using
      hg.trans_isLittleO (isLittleO_pow_id (𝕜 := ℝ) (by decide : 1 < 2))
  let ψ := ((innerSL ℂ (v : H)).comp (ContinuousLinearMap.apply ℂ H (u:H))).restrictScalars ℝ
  have hBare := ψ.hasFDerivAt.comp_hasDerivAt 0 hP
  have h := hBare.sub hgD
  rw [sub_zero] at h
  have he : (fun s => inner ℂ v (centralSchurCompression P (line s) u)) =
      fun s => ψ (P (line s))-g s := by
    funext s
    change inner ℂ v (U s u-B s (I s (C s u))) =
      inner ℂ (v:H) (P (line s) (u:H))-g s
    rw [inner_sub_right,show U s u = L (P (line s) (u:H)) from rfl,
      K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [he]
  exact h


set_option maxHeartbeats 1250000 in
/-- In the actual stationary Schur matrix, the axial derivative of the
distinguished pivot vanishes for an axial-zero central basis vector. -/
theorem hasDerivAt_stationary_centralSchur_axialPivot_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (b c e : Fin 2 → ℝ)
    (hα : Continuous α) (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGs : ∀ y i j, G y i j = G y j i)
    (hA : BoundedField (stationaryField α G c)) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic (stationaryField α G c) a) (E : ℝ)
    (basis : OrthonormalBasis (Option ι) ℂ
      (formPencil (stationaryField α G c) hA E (linkedPhase (b+(0:ℝ) • e) c 0)).ker)
    (h₀ : passiveMeanGraph {0} 0 (basis none : formGraph 0) = (basis none : formGraph 0)) :
    let P (z : ℝ × ℝ) := formPencil (stationaryField α G c) hA E (linkedPhase (b+z.2 • e) c z.1)
    HasDerivAt (fun s : ℝ => LinearMap.toMatrix basis.toBasis basis.toBasis
      (centralSchurCompression P (s,0)).toLinearMap none none) 0 0 := by
  let A := stationaryField α G c
  let b₀ := b+(0:ℝ) • e
  let P (z : ℝ × ℝ) := formPencil A hA E (linkedPhase (b+z.2 • e) c z.1)
  let line (s : ℝ) := (s,(0:ℝ))
  have hphase : AnalyticAt ℝ (linkedPhase b₀ c) 0 := by
    have h : AnalyticAt ℝ (fun s : ℝ => linkedPhase b₀ c 0+s • linkedDirection c) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    simpa only [← linkedPhase_eq_add_direction] using h
  have hP : AnalyticAt ℝ (P ∘ line) 0 :=
    (analyticAt_formPencil A hA E (linkedPhase b₀ c 0)).comp (f := linkedPhase b₀ c) hphase
  have hSym : (P (0,0)).toLinearMap.IsSymmetric :=
    Inertia.formPencil_symmetric A hA (stationaryField_symmetric α G c hGs) E (linkedPhase b₀ c 0)
  have hClosed : IsClosed ((P (0,0)).range : Set (formGraph 0)) :=
    (formPencil_finite_ker_closed_range A hA a ha hell E (linkedPhase b₀ c 0)).2
  let u := basis none
  let v : formGraph 0 := u
  have hDP := hP.differentiableAt.hasDerivAt
  have hComp := hasDerivAt_centralSchurCompression_inner P line rfl hP hSym hClosed _ hDP u u
  let ψ := ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ (formGraph 0) v)).restrictScalars ℝ
  have hBare := ψ.hasFDerivAt.comp_hasDerivAt 0 hDP
  have hZero := hasDerivAt_stationaryLinkedPencil_axialZero_diagonal α G b₀ c hα hG hA E v h₀
  have he : inner ℂ v (deriv (P ∘ line) 0 v) = 0 := hBare.unique hZero
  change HasDerivAt (fun s => inner ℂ u (centralSchurCompression P (line s) u))
    (inner ℂ v (deriv (P ∘ line) 0 v)) 0 at hComp
  rw [he] at hComp
  change HasDerivAt (fun s : ℝ => LinearMap.toMatrix basis.toBasis basis.toBasis
      (centralSchurCompression P (s,0)).toLinearMap none none) 0 0
  simpa only [LinearMap.toMatrix_apply,basis.coe_toBasis_repr_apply,basis.repr_apply_apply,
    basis.coe_toBasis,ContinuousLinearMap.coe_coe,u,line] using hComp

end PeriodicAcoustic.Class47
