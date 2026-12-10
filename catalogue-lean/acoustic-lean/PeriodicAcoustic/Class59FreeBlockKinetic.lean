import PeriodicAcoustic.Class59FourierBlockShift

/-! The maximal free transverse domain of the Hilbert block Fourier space.
An exact coefficient identity verifies the commutator on the full domain. -/

noncomputable section

open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def transverseBlockFreeDomain (β : TransversePhase) (u : TransverseBlockL2 V) : Prop :=
  Summable (fun m => ‖(freeTransverseEnergy β m : ℂ) • u m‖ ^ 2)

def transverseBlockFreeApply (β : TransversePhase) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) : TransverseBlockL2 V :=
  ⟨fun m => (freeTransverseEnergy β m : ℂ) • u m,
    memℓp_gen (by simpa only [transverseBlockFreeDomain,ENNReal.toReal_ofNat,Real.rpow_two] using hu)⟩

@[simp] theorem transverseBlockFreeApply_coeff (β : TransversePhase) (u : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) (m : TransverseMode) :
    transverseBlockFreeApply β u hu m = (freeTransverseEnergy β m : ℂ) • u m := rfl

theorem transverseBlockFreeApply_symmetric (β : TransversePhase) (u v : TransverseBlockL2 V)
    (hu : transverseBlockFreeDomain β u) (hv : transverseBlockFreeDomain β v) :
    ⟪transverseBlockFreeApply β u hu,v⟫_ℂ = ⟪u,transverseBlockFreeApply β v hv⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr with m
  simp only [transverseBlockFreeApply_coeff,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

theorem transverseBlockFreeDomain_of_coeff (β : TransversePhase)
    (X Q : TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V)
    (u : TransverseBlockL2 V) (hu : transverseBlockFreeDomain β u)
    (hCoeff : ∀ m, (freeTransverseEnergy β m : ℂ) • (X u) m =
      (X (transverseBlockFreeApply β u hu)) m + (Q u) m) :
    transverseBlockFreeDomain β (X u) := by
  unfold transverseBlockFreeDomain
  simp_rw [hCoeff]
  exact transverseBlock_summable_sq (X (transverseBlockFreeApply β u hu) + Q u)

theorem transverseBlockFree_commutator_of_coeff (β : TransversePhase)
    (X Q : TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V)
    (u : TransverseBlockL2 V) (hu : transverseBlockFreeDomain β u)
    (hCoeff : ∀ m, (freeTransverseEnergy β m : ℂ) • (X u) m =
      (X (transverseBlockFreeApply β u hu)) m + (Q u) m) :
    transverseBlockFreeApply β (X u) (transverseBlockFreeDomain_of_coeff β X Q u hu hCoeff) -
      X (transverseBlockFreeApply β u hu) = Q u := by
  apply sub_eq_iff_eq_add'.mpr
  apply lp.ext
  funext m
  change (freeTransverseEnergy β m : ℂ) • (X u) m =
    (X (transverseBlockFreeApply β u hu)) m + (Q u) m
  exact hCoeff m

/-- On the maximal domain, the pairing of an exact commutator with a
skew-adjoint correction is twice the real part of the residual pairing. -/
theorem transverseBlockFree_commutator_pairing [CompleteSpace V] (β : TransversePhase) (e : ℝ)
    (X Q : TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V) (hX : X.adjoint = -X)
    (u : TransverseBlockL2 V) (hu : transverseBlockFreeDomain β u)
    (hCoeff : ∀ m, (freeTransverseEnergy β m : ℂ) • (X u) m =
      (X (transverseBlockFreeApply β u hu)) m + (Q u) m) :
    (⟪Q u,u⟫_ℂ).re =
      2*(⟪X u,transverseBlockFreeApply β u hu-(e : ℂ) • u⟫_ℂ).re := by
  have hGraph := transverseBlockFree_commutator_of_coeff β X Q u hu hCoeff
  have hSkew (v : TransverseBlockL2 V) :
      (⟪X v,u⟫_ℂ).re = -(⟪X u,v⟫_ℂ).re := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hX]
    change (⟪v,-X u⟫_ℂ).re = _
    rw [inner_neg_right,Complex.neg_re,← inner_conj_symm (𝕜 := ℂ) v (X u),Complex.conj_re]
  have hDiag : (⟪X u,u⟫_ℂ).re = 0 := by
    linarith only [hSkew u]
  rw [← hGraph,inner_sub_left,Complex.sub_re,transverseBlockFreeApply_symmetric β _ u _ hu,
    hSkew,inner_sub_right,inner_smul_right]
  simp only [Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,hDiag,mul_zero,zero_mul,sub_zero]
  ring

end PeriodicAcoustic.Class59
