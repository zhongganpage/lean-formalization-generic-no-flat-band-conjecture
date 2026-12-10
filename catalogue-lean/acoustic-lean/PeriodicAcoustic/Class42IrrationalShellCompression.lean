import PeriodicAcoustic.Class42IrrationalShellAverage
import PeriodicAcoustic.Class39ShellMatrixPhysical

/-! A physical finite-trace compression is controlled by the shifted
row coefficient mass. The source and target use their own free shells. -/

noncomputable section

open Filter Set UnitAddTorus MeasureTheory
open scoped BigOperators Classical ENNReal Topology

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private def shiftedModeEmbedding : (Σ _ : ℤ, TransverseIndex) ↪ Index where
  toFun p := shellMatrixMode p.1 p.2
  inj' := by
    rintro ⟨r,n⟩ ⟨s,m⟩ h
    have hrs : r = s := congrFun h 0
    subst s
    have hnm : n = m := funext fun j => congrFun h j.succ
    subst m
    rfl

private theorem mem_shiftedModeFinset
    (rows : Finset ℤ) (S : ℤ → Finset TransverseIndex) (n : Index) :
    n ∈ ((rows.sigma S).map shiftedModeEmbedding) ↔
      n 0 ∈ rows ∧ finiteHopTransverseIndex n ∈ S (n 0) := by
  constructor
  · rintro hn
    obtain ⟨⟨r,m⟩,hmem,rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_sigma.mp hmem
  · intro hn
    refine Finset.mem_map.mpr ⟨⟨n 0,finiteHopTransverseIndex n⟩,Finset.mem_sigma.mpr hn,?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem shifted_shellPair_sum_le_mass
    (C : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    (S : ℤ → Finset TransverseIndex)
    (hS : ∀ r n, n ∈ S r ↔ n ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c r))
    (e : ℤ × ℤ) (f : TransverseIndex → ℝ) :
    (∑ n ∈ S e.2, ∑ m ∈ S e.1, ENNReal.ofReal (f (n-m))) ≤
      ∑' q : TransverseIndex, ∑' m : TransverseIndex,
        (shiftedRowPairPhases C E L c e q m).indicator (fun _ => ENNReal.ofReal (f q)) b := by
  let g (q m : TransverseIndex) :=
    (shiftedRowPairPhases C E L c e q m).indicator (fun _ => ENNReal.ofReal (f q)) b
  have hg (m : TransverseIndex) (hm : m ∈ S e.1) (n : TransverseIndex) (hn : n ∈ S e.2) :
      g (n-m) m = ENNReal.ofReal (f (n-m)) := by
    apply Set.indicator_of_mem
    change m ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c e.1) ∧
      m+(n-m) ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c e.2)
    rw [show m+(n-m) = n by abel]
    exact ⟨(hS _ _).mp hm,(hS _ _).mp hn⟩
  have hRow (m : TransverseIndex) (hm : m ∈ S e.1) :
      (∑ n ∈ S e.2, ENNReal.ofReal (f (n-m))) ≤ ∑' q, g q m := by
    calc
      _ = ∑ n ∈ S e.2, g (n-m) m := Finset.sum_congr rfl fun n hn => (hg m hm n hn).symm
      _ = ∑ q ∈ (S e.2).image (fun n => n-m), g q m := by
        rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
      _ ≤ _ := ENNReal.sum_le_tsum _
  rw [Finset.sum_comm]
  exact ((Finset.sum_le_sum hRow).trans (ENNReal.sum_le_tsum _)).trans_eq
    (ENNReal.tsum_comm (f := fun m q => g q m))

/-- For every physical shell projection, the squared compression
norm is bounded by the coefficient mass with shifted row endpoints. -/
theorem ofReal_shiftedShellCompression_norm_sq_le
    (C : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    (rows : Finset ℤ) (S : ℤ → Finset TransverseIndex)
    (hS : ∀ r n, n ∈ S r ↔ n ∈ freeTransverseShell C (2*Real.pi) E L (shiftedTransversePhase b c r))
    (D : Finset (ℤ × ℤ)) (hD : D ⊆ rows ×ˢ rows) (K : CellL2 →L[ℂ] CellL2)
    (coeff : (ℤ × ℤ) → TransverseIndex → ℂ)
    (hCoeff : ∀ r ∈ rows, ∀ s ∈ rows, ∀ n ∈ S r, ∀ m ∈ S s,
      mFourierCoeff (K (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n) =
        if (s,r) ∈ D then coeff (s,r) (n-m) else 0) :
    let χ := constantFiniteHopShellProjection C E L b c rows
    ENNReal.ofReal (‖χ.comp (K.comp χ)‖^2) ≤
      shiftedRowCoefficientMass C E L c D (fun e q => ‖coeff e q‖^2) b := by
  let F := (rows.sigma S).map shiftedModeEmbedding
  have hχ : constantFiniteHopShellProjection C E L b c rows = finiteFourierShellProjection F := by
    ext f : 1
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [mFourierBasis_repr,constantFiniteHopShellProjection_coeff,finiteFourierShellProjection_coeff]
    have hn : n ∈ F ↔ n ∈ constantFiniteHopShell C E L b c rows := by
      rw [mem_shiftedModeFinset,hS]
      rfl
    by_cases h : n ∈ F
    · rw [ite_eq_left (hn.mp h),ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hn.mpr h')),ite_eq_right h]
  dsimp only
  rw [hχ]
  refine (ENNReal.ofReal_le_ofReal (fourierMask_opNorm_sq_le F K)).trans ?_
  have heq :
      (∑ n ∈ F, ∑ m ∈ F, ‖mFourierCoeff (K (mFourierBasis m)) n‖^2) =
        ∑ r ∈ rows, ∑ n ∈ S r, ∑ s ∈ rows, ∑ m ∈ S s,
          if (s,r) ∈ D then ‖coeff (s,r) (n-m)‖^2 else 0 := by
    simp only [F,Finset.sum_map,Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro s hs
    apply Finset.sum_congr rfl
    intro m hm
    change ‖mFourierCoeff (K (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n)‖^2 = _
    rw [hCoeff r hr s hs n hn m hm]
    split_ifs <;> simp
  rw [heq]
  let f (e : ℤ × ℤ) := ∑ n ∈ S e.2, ∑ m ∈ S e.1, ‖coeff e (n-m)‖^2
  have hf : (∑ r ∈ rows, ∑ n ∈ S r, ∑ s ∈ rows, ∑ m ∈ S s,
          if (s,r) ∈ D then ‖coeff (s,r) (n-m)‖^2 else 0) = ∑ e ∈ D, f e := by
    have hSwap : (∑ r ∈ rows, ∑ n ∈ S r, ∑ s ∈ rows, ∑ m ∈ S s,
        if (s,r) ∈ D then ‖coeff (s,r) (n-m)‖^2 else 0) =
        ∑ r ∈ rows, ∑ s ∈ rows, ∑ n ∈ S r, ∑ m ∈ S s,
          if (s,r) ∈ D then ‖coeff (s,r) (n-m)‖^2 else 0 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hSwap,Finset.sum_comm]
    have he := Finset.sum_product rows rows (fun e : ℤ × ℤ => if e ∈ D then f e else 0)
    have he' : (∑ s ∈ rows, ∑ r ∈ rows, ∑ n ∈ S r, ∑ m ∈ S s,
        if (s,r) ∈ D then ‖coeff (s,r) (n-m)‖^2 else 0) =
        ∑ s ∈ rows, ∑ r ∈ rows, if (s,r) ∈ D then f (s,r) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : (s,r) ∈ D <;> simp only [h,ite_true,ite_false,Finset.sum_const_zero,f]
    rw [he',← he,← Finset.sum_filter]
    congr 1
    ext e
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun he => hD he)
  rw [hf,ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold shiftedRowCoefficientMass
  apply Finset.sum_le_sum
  intro e _
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact shifted_shellPair_sum_le_mass C E L b c S hS e (fun q => ‖coeff e q‖^2)

/-- Uniform high-energy compression for physical finite traces whose
shifted convolution coefficients have uniform squared mass. -/
theorem eventually_uniform_shiftedShellCompression_lt_outside
    {ι : Type*} (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L M δ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (c : TransversePhase) (hc : ∃ i : Fin 2, Irrational (c i))
    (rows : Finset ℤ) (D : Finset (ℤ × ℤ)) (hD : ∀ e ∈ D, e.1 ≠ e.2) (hRows : D ⊆ rows ×ˢ rows)
    (K : ι → CellL2 →L[ℂ] CellL2) (coeff : ι → (ℤ × ℤ) → TransverseIndex → ℂ)
    (hCoeff : ∀ i, ∀ r ∈ rows, ∀ s ∈ rows, ∀ n m : TransverseIndex,
      mFourierCoeff (K i (mFourierBasis (shellMatrixMode s m))) (shellMatrixMode r n) =
        if (s,r) ∈ D then coeff i (s,r) (n-m) else 0)
    (hMass : ∀ i, ∀ e ∈ D, (∑' q, ‖coeff i e q‖^2) ≤ M)
    (hSum : ∀ i, ∀ e ∈ D, Summable fun q => ‖coeff i e q‖^2) :
    ∀ᶠ E : ℝ in atTop, ∀ i (B : Set TransversePhase), volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        let χ := constantFiniteHopShellProjection C E L b c rows
        ‖χ.comp ((K i).comp χ)‖ < δ := by
  have hι := eventually_uniform_shiftedRowCoefficientMass_lt_outside
    C hCsym ha hL (sq_pos_of_pos hδ) hell c hc D hD (M := M)
  filter_upwards [hι] with E hE
  intro i B hB
  obtain ⟨b,hb,hBout,hMass'⟩ := hE (fun e q => ‖coeff i e q‖^2) (fun _ _ _ => sq_nonneg _)
    (hSum i) (hMass i) B hB
  refine ⟨b,hb,hBout,?_⟩
  have hp : 0 < 2*Real.pi := by positivity
  let shell (r : ℤ) := freeTransverseShell_finite C ha hp hell E L (shiftedTransversePhase b c r)
  have ht := ofReal_shiftedShellCompression_norm_sq_le C E L b c rows
    (fun r => (shell r).toFinset) (fun r _ => (shell r).mem_toFinset)
    D hRows (K i) (coeff i) (fun r hr s hs n _ m _ => hCoeff i r hr s hs n m)
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp
    (((ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hδ)).mp (ht.trans_lt hMass')))

end PeriodicAcoustic.Class42
