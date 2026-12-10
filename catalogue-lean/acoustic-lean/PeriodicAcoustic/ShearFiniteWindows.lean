import PeriodicAcoustic.PhysicalShearAdjustment

/-! Finiteness of two-fibre collision parameters on compact parameter
intervals and bounded energy windows for the volume-preserving shears. -/

noncomputable section
open Set
open scoped ContDiff Topology
namespace PeriodicAcoustic

theorem physicalShearAdjustment_collisions_finite_below {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j,A x i j=A x j i) (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j,K i j=K j i)
    (hPSD : RealElliptic (constantTensor K hK).field 0) (k₀ k₁ : Phase)
    (hgap : ∀ M > 0, ∃ δ > 0, ∀ E ∈ Icc 0 M,
      eitherSpectralGap (range (constantModeEnergy K k₀)) (range (constantModeEnergy K k₁)) E δ)
    (s₀ s₁ M : ℝ) :
    let P := shearPullbackField ψ (constantTensor K hK).field
    (∀ s∈Icc s₀ s₁, ∃ a>0, RealElliptic (affineField A P s) a) →
    {s ∈ Icc s₀ s₁ | ∃ E ≤ M, Present (affineField A P s) k₀ E ∧ Present (affineField A P s) k₁ E}.Finite := by
  let P₀ := (constantTensor K hK).field
  let P := shearPullbackField ψ P₀
  let C := shearPullbackField (-ψ) A
  let J := constantAdjustmentDomain C K hK
  let V := Icc s₀ s₁ ×ˢ Icc 0 M
  have hn : TransverseFunction (-ψ) := fun y z h => congrArg Neg.neg (hp y z h)
  have he (s : ℝ) : shearPullbackField (-ψ) (affineField A P s) = affineField C P₀ s := by
    rw [shearPullbackField_affine]; congr 1
    simpa only [neg_neg] using shearPullbackField_inverse hn P₀
  have hfloor (s : ℝ) : (∃ a>0,RealElliptic (affineField A P s) a) ↔ s∈J := by
    constructor
    · rintro ⟨a,ha,hfloor⟩
      obtain ⟨b,hb,hb'⟩ := shearPullbackField_elliptic hn hψ.neg ha hfloor
      exact ⟨b,hb,he s ▸ hb'⟩
    · rintro ⟨a,ha,hfloor⟩
      rw [← he s] at hfloor
      obtain ⟨b,hb,hb'⟩ := shearPullbackField_elliptic hp hψ ha hfloor
      rw [shearPullbackField_inverse hp] at hb'
      exact ⟨b,hb,hb'⟩
  dsimp only
  intro hI
  have hP : BoundedField P := shearPullbackField_bounded hp hψ (constantTensor K hK).boundedField
  have hPs : ∀ x i j,P x i j=P x j i := shearPullbackField_symmetric _ (by
    intro x i j; simpa only [P₀,constantTensor_field] using hK i j)
  have hcnt : {t ∈ J | ∃ e, Present (affineField A P t) k₀ e ∧ Present (affineField A P t) k₁ e}.Countable := by
    apply (physicalShearAdjustment_collisions_countable hp hψ A hA hs K hK hPSD k₀ k₁ hgap).mono
    intro t ht
    exact ⟨(hfloor t).mpr ht.1,ht.2⟩
  have h := affine_two_phase_collision_finite_on_compact A P hA hP k₀ k₁
    (K := V) (isCompact_Icc.prod isCompact_Icc) (J := J)
    (fun p hp' => (constantAdjustmentDomain_isOpen C K hK).mem_nhds ((hfloor p.1).mp (hI _ hp'.1)))
    (fun _ h => h.2.1) (fun t ht => (hfloor t).mpr ht)
    (fun t _ x i j => by simp only [affineField,hs x i j,hPs x i j])
    hcnt
  apply h.subset
  rintro s ⟨hs',E,hEM,h₀,h₁⟩
  obtain ⟨a,ha,ha'⟩ := hI s hs'
  have hE := present_nonneg ha.le (affineField_bounded A P hA hP s) ha' h₀
  exact ⟨(s,E),⟨⟨hs',hE,hEM⟩,h₀,h₁⟩,rfl⟩

end PeriodicAcoustic
