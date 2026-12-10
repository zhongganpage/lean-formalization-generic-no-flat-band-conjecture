import PeriodicAcoustic.SelfAdjointFibre

/-! Variational realization of a weighted first-order factor. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark030

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A weak resolvent of the weighted first-order form is one-to-one
and symmetric. The associated inverse graph is self-adjoint. -/
theorem weightedFactor_selfAdjoint_of_weak_resolvent
    (P : H →ₗ.[ℂ] K) (hDense : Dense (P.domain : Set H))
    (Q : K →L[ℂ] K) (hQ : Q.toLinearMap.IsSymmetric)
    (R : H →L[ℂ] H)
    (hSolve : ∀ f : H, ∃ u : P.domain, (u : H) = R f ∧ ∀ v : P.domain,
      inner ℂ (v : H) (u : H) + inner ℂ (P v) (Q (P u)) = inner ℂ (v : H) f) :
    ∃ hi : Function.Injective R, IsSelfAdjoint (shiftedInversePMap R hi) := by
  have hzero (f : H) (hf : R f = 0) : f = 0 := by
    obtain ⟨u,hu,hform⟩ := hSolve f
    have hu₀ : u = 0 := Subtype.ext (hu.trans hf)
    have hker : (P.domain : Set H) ⊆ {v : H | inner ℂ v f = 0} := by
      intro v hv
      have hw := hform ⟨v,hv⟩
      simpa [hu₀] using hw.symm
    have hclosed : IsClosed {v : H | inner ℂ v f = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hff : inner ℂ f f = 0 := closure_minimal hker hclosed (hDense f)
    exact inner_self_eq_zero.mp hff
  have hi : Function.Injective R := by
    intro f g hfg
    apply sub_eq_zero.mp
    exact hzero (f-g) (by rw [map_sub,hfg,sub_self])
  have hsym : R.toLinearMap.IsSymmetric := by
    intro f g
    obtain ⟨u,hu,huf⟩ := hSolve f
    obtain ⟨v,hv,hvg⟩ := hSolve g
    change inner ℂ (R f) g = inner ℂ f (R g)
    calc
      _ = inner ℂ (u : H) (v : H) + inner ℂ (P u) (Q (P v)) := by
        rw [← hu,hvg u]
      _ = conj (inner ℂ (v : H) (u : H) + inner ℂ (P v) (Q (P u))) := by
        have hw : inner ℂ (Q (P u)) (P v) = inner ℂ (P u) (Q (P v)) := hQ (P u) (P v)
        rw [map_add,inner_conj_symm,inner_conj_symm,hw]
      _ = inner ℂ f (R g) := by rw [huf v,inner_conj_symm,hv]
  exact ⟨hi,isSelfAdjoint_shiftedInversePMap R hi hsym⟩

/-- A weak solution places the weighted derivative in the actual adjoint domain. -/
theorem weightedFactor_weak_solution_adjoint
    (P : H →ₗ.[ℂ] K) (hDense : Dense (P.domain : Set H))
    (Q : K →L[ℂ] K) (u : P.domain) (f : H)
    (hSolve : ∀ v : P.domain,
      inner ℂ (v : H) (u : H) + inner ℂ (P v) (Q (P u)) = inner ℂ (v : H) f) :
    ∃ hq : Q (P u) ∈ P.adjoint.domain, P.adjoint ⟨Q (P u),hq⟩ = f - (u : H) := by
  have heq (v : P.domain) :
      inner ℂ (f - (u : H)) (v : H) = inner ℂ (Q (P u)) (P v) := by
    have h := congrArg (starRingEnd ℂ) (hSolve v)
    rw [map_add,inner_conj_symm,inner_conj_symm,inner_conj_symm] at h
    rw [inner_sub_left,← h,add_sub_cancel_left]
  have hq := P.mem_adjoint_domain_of_exists (Q (P u)) ⟨f - (u : H),heq⟩
  exact ⟨hq,P.adjoint_apply_eq hDense ⟨Q (P u),hq⟩ heq⟩

/-- The inverse graph is exactly the graph of the actual adjoint sandwich,
with the domain of the outer adjoint included. -/
theorem weightedFactor_graph_iff
    (P : H →ₗ.[ℂ] K) (hDense : Dense (P.domain : Set H))
    (Q : K →L[ℂ] K) (hQ : ∀ z, 0 ≤ (inner ℂ z (Q z)).re)
    (R : H →L[ℂ] H) (hi : Function.Injective R)
    (hSolve : ∀ f : H, ∃ u : P.domain, (u : H) = R f ∧ ∀ v : P.domain,
      inner ℂ (v : H) (u : H) + inner ℂ (P v) (Q (P u)) = inner ℂ (v : H) f)
    (x y : H) :
    (x,y) ∈ (shiftedInversePMap R hi).graph ↔
      ∃ u : P.domain, (u : H) = x ∧
        ∃ hq : Q (P u) ∈ P.adjoint.domain, P.adjoint ⟨Q (P u),hq⟩ = y := by
  rw [mem_shiftedInversePMap_graph]
  constructor
  · rintro ⟨f,hx,hy⟩
    obtain ⟨u,hu,hw⟩ := hSolve f
    obtain ⟨hq,hAdj⟩ := weightedFactor_weak_solution_adjoint P hDense Q u f hw
    exact ⟨u,hu.trans hx,hq,by rw [hAdj,hu,hx,hy]⟩
  · rintro ⟨u,hu,hq,hy⟩
    let f := (u : H) + y
    obtain ⟨v,hv,hvForm⟩ := hSolve f
    have huForm (z : P.domain) :
        inner ℂ (z : H) (u : H) + inner ℂ (P z) (Q (P u)) = inner ℂ (z : H) f := by
      have h := congrArg (starRingEnd ℂ) (P.adjoint_isFormalAdjoint hDense ⟨Q (P u),hq⟩ z)
      rw [hy,inner_conj_symm,inner_conj_symm] at h
      rw [← h,← inner_add_right]
    let w : P.domain := u - v
    have hui : inner ℂ (w : H) (w : H) =
        inner ℂ (w : H) (u : H) - inner ℂ (w : H) (v : H) := by
      change inner ℂ (w : H) ((u : H) - (v : H)) = _
      rw [inner_sub_right]
    have hQi : Q (P w) = Q (P u) - Q (P v) := by
      have hP : P w = P u - P v := P.toFun.map_sub u v
      rw [hP,map_sub]
    have hsum : inner ℂ (w : H) (w : H) + inner ℂ (P w) (Q (P w)) = 0 := by
      rw [hui,hQi,inner_sub_right]
      linear_combination huForm w - hvForm w
    have hnorm : ‖(w : H)‖ ^ 2 + (inner ℂ (P w) (Q (P w))).re = 0 := by
      have hself := (norm_sq_eq_re_inner (𝕜 := ℂ) (w : H)).symm
      change (inner ℂ (w : H) (w : H)).re = ‖(w : H)‖ ^ 2 at hself
      simpa only [Complex.add_re,hself,Complex.zero_re] using
        congrArg Complex.re hsum
    have hw₀ : (w : H) = 0 := by
      apply norm_eq_zero.mp
      nlinarith [hQ (P w), norm_nonneg (w : H)]
    have huv : u = v := sub_eq_zero.mp (Subtype.ext hw₀)
    refine ⟨f,by rw [← hv,← huv,hu],?_⟩
    change (u : H) + y - x = y
    rw [hu]
    abel

end PeriodicAcoustic.Remark030
