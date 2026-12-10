import PeriodicAcoustic.ResidualTruncationBoundary
import PeriodicAcoustic.ResidualTruncationPhysicalForced

/-! Exact outgoing Fourier rows of a physical forced solution, and the
quantitative residual bound for a truncated physical column. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem mode_inner_eq_fourierCoeff (k : Phase) (m : Index) (f : CellL2) :
    inner ℂ (modeVector k m).val f = mFourierCoeff f m := by
  change inner ℂ (mFourierBasis (d := Fin 3) m) f = _
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr]

private theorem fourierCoeff_basis_mode (m l : Index) :
    mFourierCoeff (mFourierBasis (d := Fin 3) l) m = if m = l then 1 else 0 := by
  rw [← mFourierBasis_repr, HilbertBasis.repr_self]
  simp [lp.single_apply,Pi.single,Function.update_apply]

private theorem TrigTensor.shiftedEntry_zero_outside_row (A : TrigTensor) (q : Phase) (s : ℝ)
    {m n : Index} (hn : n ∉ A.outgoing m) : A.shiftedEntry q s m n = 0 := by
  have hne : m ≠ n := by
    rintro rfl
    exact hn (Finset.mem_insert_self _ _)
  rw [TrigTensor.shiftedEntry, A.normalizedEntry_hermitian q m n,
    A.normalizedEntry_zero_outside q hn, ite_eq_right hne, map_zero, sub_zero]

/-- Testing a dimensionless physical forced equation on a single plane wave
gives its exact shifted Fourier row. Any finite input set containing the row's
outgoing modes gives the same identity, without truncating the solution itself. -/
theorem TrigTensor.shiftedRow_eq_fourier_of_weak_forcing (A : TrigTensor) (q : Phase) (s : ℝ)
    (u : FormVector (physicalPhase q)) (f : CellL2)
    (hforced : ∀ v : FormVector (physicalPhase q), weakForm A.field v u = ((4*Real.pi^2 : ℝ) : ℂ)*
      ((s : ℂ)*inner ℂ v.val u.val+inner ℂ v.val f))
    (m : Index) (S : Finset Index) (hS : A.outgoing m ⊆ S) :
    ∑ n ∈ S, A.shiftedEntry q s m n*mFourierCoeff u.val n = mFourierCoeff f m := by
  classical
  let k := physicalPhase q
  let P := ((4*Real.pi^2 : ℝ) : ℂ)
  have hP : P ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hscaled (n : Index) : A.blochEntry k m n = P*A.normalizedEntry q m n :=
    A.physical_entry_eq_scaled q m n
  have hsum : weakForm A.field (modeVector k m) u =
      P*(∑ n ∈ A.outgoing m, A.normalizedEntry q m n*mFourierCoeff u.val n) := by
    rw [weakForm_outgoing,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← A.blochEntry_hermitian k m n,hscaled,mul_assoc]
  have he := hforced (modeVector k m)
  rw [hsum, mode_inner_eq_fourierCoeff, mode_inner_eq_fourierCoeff] at he
  have hrow := mul_left_cancel₀ hP he
  have hm : m ∈ A.outgoing m := Finset.mem_insert_self _ _
  have hdiag : (∑ n ∈ A.outgoing m, (if m = n then (s : ℂ) else 0)*mFourierCoeff u.val n) =
      (s : ℂ)*mFourierCoeff u.val m := by
    rw [Finset.sum_eq_single_of_mem m hm (fun n _ hne => by simp [Ne.symm hne]),ite_eq_left rfl]
  rw [← Finset.sum_subset hS (fun n _ hn => by rw [A.shiftedEntry_zero_outside_row q s hn,zero_mul])]
  unfold TrigTensor.shiftedEntry
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [hrow,hdiag,add_sub_cancel_left]

/-- Truncation against a general forcing supported in the retained cube
leaves exactly the boundary commutator in each forced row. -/
theorem TrigTensor.truncated_forcedRow_eq_modeCubeCommutator (A : TrigTensor)
    (q : Phase) (s : ℝ) (J : ℕ) (S : Finset Index) (c : Index → ℂ) {m : Index} (b : ℂ)
    (hS : modeCube J ⊆ S) (hsource : m ∉ modeCube J → b = 0)
    (hrow : ∑ n ∈ S, A.shiftedEntry q s m n*c n = b) :
    (∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n)-b =
      ∑ n ∈ S, A.modeCubeCommutatorEntry q J m n*c n := by
  classical
  have hentry (n : Index) : A.modeCubeCommutatorEntry q J m n =
      ((if n ∈ modeCube J then (1 : ℂ) else 0)-(if m ∈ modeCube J then (1 : ℂ) else 0))*
        A.shiftedEntry q s m n := by
    by_cases he : m = n
    · subst n; simp [TrigTensor.modeCubeCommutatorEntry]
    · simp [TrigTensor.modeCubeCommutatorEntry,TrigTensor.shiftedEntry,he]
  have hcut : (∑ n ∈ S, (if n ∈ modeCube J then (1 : ℂ) else 0)* (A.shiftedEntry q s m n*c n)) =
      ∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n := by
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    congr 1
    ext n
    exact ⟨fun hn => (Finset.mem_filter.mp hn).2,fun hn => Finset.mem_filter.mpr ⟨hS hn,hn⟩⟩
  simp_rw [hentry,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum (a := (if m ∈ modeCube J then (1 : ℂ) else 0))]
  rw [hcut,hrow]
  by_cases hm : m ∈ modeCube J
  · simp [hm]
  · simp [hm,hsource hm]

/-- The advertised outgoing row set includes every nonzero residual row
for a forcing supported in the source cube. -/
theorem TrigTensor.truncated_forcedRow_zero_outside_residualRows (A : TrigTensor)
    (q : Phase) (s : ℝ) (K J : ℕ) (c b : Index → ℂ)
    (hb : ∀ m ∉ modeCube K, b m = 0) (m : Index)
    (hm : m ∉ A.residualRows (modeCube K) (modeCube J)) :
    (∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n)-b m = 0 := by
  have hmk : m ∉ modeCube K := fun h => hm (Finset.mem_union_left _ h)
  rw [hb m hmk,sub_zero]
  apply Finset.sum_eq_zero
  intro n hn
  have hout : m ∉ A.outgoing n := fun h => hm (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨n,hn,h⟩))
  rw [A.shiftedEntry_zero_outside q s hout,zero_mul]

/-- The residual of the truncated physical solution for any unit forcing
supported in the source cube. The inner weight radius may be larger than
the source radius, so the estimate is uniform in the forcing without a
factor for the number of source modes. -/
theorem TrigTensor.exists_quantitative_residual_of_physical_weak_forcing
    (A : TrigTensor) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (_ : ∀ j, |q j| ≤ 1/2) (K K₁ J : ℕ) (T : Finset Index)
      (s B M : ℝ) (u : FormVector (physicalPhase q)) (f : CellL2),
      K ≤ K₁ → K₁ ≤ J → 0 ≤ B → s ≤ B → 0 ≤ M → ‖u.val‖ ≤ M → ‖f‖ ≤ 1 →
      2*B+2 ≤ (a/2)*((K₁ : ℝ)+1/2)^2 →
      (∀ n ∉ modeCube K, mFourierCoeff f n = 0) →
      (∀ v : FormVector (physicalPhase q), weakForm A.field v u = ((4*Real.pi^2 : ℝ) : ℂ)*
        ((s : ℂ)*inner ℂ v.val u.val+inner ℂ v.val f)) →
      (∑ m ∈ T, ‖(∑ n ∈ modeCube J, A.shiftedEntry q s m n*mFourierCoeff u.val n)-mFourierCoeff f m‖^2) ≤
        ((A.modeCubeCommutatorBound J)*Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K₁)))^2 * (2*(1+M))^2 := by
  classical
  obtain ⟨ε,hε,hweighted⟩ := A.exists_cappedFourier_physical_forced_norm_bound ha hell
  refine ⟨ε,hε,fun q hq K K₁ J T s B M u f hKK hKJ hB hs hM hUM hf hthreshold hfs hforced => ?_⟩
  let c := mFourierCoeff u.val
  let b := mFourierCoeff f
  let N := max 0 ((J : ℝ)-A.fourierHopRadiusBound-K₁)
  let S := modeCube J ∪ T.biUnion A.outgoing
  have hN : 0 ≤ N := le_max_left _ _
  have hcap : (J : ℝ)-A.fourierHopRadiusBound-K₁ ≤ N := le_max_right _ _
  have hJS : modeCube J ⊆ S := Finset.subset_union_left
  have hTS (m : Index) (hm : m ∈ T) : A.outgoing m ⊆ S :=
    fun _ hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,hm,hn⟩)
  have hsub (p r : ℕ) (hpr : p ≤ r) : modeCube p ⊆ modeCube r :=
    fun n hn => (mem_modeCube_iff_radius_le r n).mpr
      (((mem_modeCube_iff_radius_le p n).mp hn).trans (by exact_mod_cast hpr))
  have hfsub (n : Index) (hn : n ∉ modeCube K₁) : b n = 0 := hfs n (fun h => hn (hsub K K₁ hKK h))
  obtain ⟨w,hw,hwNorm⟩ := hweighted q hq u f K₁ N B s M hN hB hs hM hUM hf hthreshold hfsub hforced
  have hmass : (∑ n ∈ S, ‖(cappedFourierWeight ε K₁ N n : ℂ)*c n‖^2) ≤ (2*(1+M))^2 := by
    have heq : (∑ n ∈ S, ‖(cappedFourierWeight ε K₁ N n : ℂ)*c n‖^2) = ∑ n ∈ S, ‖mFourierCoeff w.val n‖^2 := by
      exact Finset.sum_congr rfl (fun n _ => by rw [hw])
    rw [heq]
    have hsum := (hasSum_sq_mFourierCoeff w.val).summable.sum_le_tsum S
      (fun n _ => sq_nonneg ‖mFourierCoeff w.val n‖)
    change _ ≤ mass (mFourierCoeff w.val) at hsum
    rw [mass_eq_norm] at hsum
    exact hsum.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*(1+M))).mpr hwNorm)
  have hrow (m : Index) (hm : m ∈ T) : (∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n)-b m =
      ∑ n ∈ S, A.modeCubeCommutatorEntry q J m n*c n :=
    A.truncated_forcedRow_eq_modeCubeCommutator q s J S c (b m) hJS
      (fun hn => hfs m (fun h => hn (hsub K J (hKK.trans hKJ) h)))
      (A.shiftedRow_eq_fourier_of_weak_forcing q s u f hforced m S (hTS m hm))
  change (∑ m ∈ T, ‖(∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n)-b m‖^2) ≤ _
  have hres : (∑ m ∈ T, ‖(∑ n ∈ modeCube J, A.shiftedEntry q s m n*c n)-b m‖^2) =
      ∑ m ∈ T, ‖∑ n ∈ S, A.modeCubeCommutatorEntry q J m n*c n‖^2 :=
    Finset.sum_congr rfl (fun m hm => by rw [hrow m hm])
  rw [hres]
  exact (A.modeCubeCommutator_norm_sq_le_exponential q hq J T S c hε.le hcap).trans
    (mul_le_mul_of_nonneg_left hmass (sq_nonneg _))

/-- A physical Fourier-basis forced solve produces the complete outgoing
column residual, with the quadratic boundary factor and exponential tail.
`M` bounds the original unweighted physical norm. The row set `T` can be
chosen to include the entire outgoing residual. -/
theorem TrigTensor.exists_quantitative_residualColumn_of_physical_weak_forcing
    (A : TrigTensor) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A.field a) :
    ∃ ε > 0, ∀ (q : Phase) (_ : ∀ j, |q j| ≤ 1/2) (K J : ℕ) (T : Finset Index)
      (s B M : ℝ) (l : Index) (u : FormVector (physicalPhase q)),
      K ≤ J → l ∈ modeCube K → 0 ≤ B → s ≤ B → 0 ≤ M → ‖u.val‖ ≤ M →
      2*B+2 ≤ (a/2)*((K : ℝ)+1/2)^2 →
      (∀ v : FormVector (physicalPhase q), weakForm A.field v u = ((4*Real.pi^2 : ℝ) : ℂ)*
        ((s : ℂ)*inner ℂ v.val u.val+inner ℂ v.val (mFourierBasis (d := Fin 3) l))) →
      (∑ m ∈ T, ‖A.residual q s (modeCube J) (fun n _ => mFourierCoeff u.val n) m l‖^2) ≤
        ((A.modeCubeCommutatorBound J)*Real.exp (-ε*((J : ℝ)-A.fourierHopRadiusBound-K)))^2 * (2*(1+M))^2 := by
  classical
  obtain ⟨ε,hε,hbound⟩ := A.exists_quantitative_residual_of_physical_weak_forcing ha hell
  refine ⟨ε,hε,fun q hq K J T s B M l u hKJ hl hB hs hM hUM hthreshold hforced => ?_⟩
  let f : CellL2 := mFourierBasis (d := Fin 3) l
  have hf : ‖f‖ ≤ 1 := (mFourierBasis.orthonormal.norm_eq_one l).le
  have hfs (n : Index) (hn : n ∉ modeCube K) : mFourierCoeff f n = 0 := by
    have hne : n ≠ l := fun he => hn (he.symm ▸ hl)
    simp only [f,fourierCoeff_basis_mode,ite_eq_right hne]
  simpa only [f,fourierCoeff_basis_mode,TrigTensor.residual,TrigTensor.shiftedEntry] using
    hbound q hq K K J T s B M u f le_rfl hKJ hB hs hM hUM hf hthreshold hfs hforced

end PeriodicAcoustic
