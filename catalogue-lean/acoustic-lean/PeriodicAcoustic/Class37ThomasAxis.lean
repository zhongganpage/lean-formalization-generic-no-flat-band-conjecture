import PeriodicAcoustic.ConstantPotential

/-! Thomas's dual direction can be chosen at any distinguished axis. For
a transverse block this gives a witness inside the zero-axial phase plane. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace

/-- Solve (Bd=e_j) for the marked dual direction. -/
theorem constantThomasAxisDirection_exists (B : Fin 3 → Fin 3 → ℝ) (hB)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a) (axis : Fin 3) :
    ∃ d : Phase, ∀ i, (∑ j, B i j * d j) = if i = axis then 1 else 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := B
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hMv (i : Fin 3) : ∑ j, B i j * v j = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    have he := hell 0 v
    simp only [constantTensor_field] at he
    have hform : (∑ i, ∑ j, B i j * (v i * v j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      calc
        _ = v i * (∑ j, B i j * v j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hMv,mul_zero]
    rw [hform] at he
    have hsum : (∑ i, v i^2) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right he ha) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change v = 0
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsum i
      (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hi
  obtain ⟨d,hd⟩ := LinearMap.injective_iff_surjective.mp hinj
    (fun i : Fin 3 => if i = axis then (1 : ℝ) else 0)
  exact ⟨d,fun i => congrFun hd i⟩

/-- Real phase π at the marked axis, imaginary phase τd. -/
def constantThomasAxisPhase (axis : Fin 3) (d : Phase) (τ : ℝ) (i : Fin 3) : ℂ :=
  ⟨if i = axis then Real.pi else 0, τ*d i⟩

theorem constantThomasAxis_symbol_im (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (axis : Fin 3) (d : Phase) (hd : ∀ i, (∑ j, B i j * d j) = if i = axis then 1 else 0)
    (τ E : ℝ) (n : Index) :
    (complexConstantSymbol B (constantThomasAxisPhase axis d τ) n - (E : ℂ)).im =
      2*Real.pi*τ*(2*(n axis : ℝ)+1) := by
  let p (i : Fin 3) := 2*Real.pi*(n i : ℝ) + if i = axis then Real.pi else 0
  let Z (i : Fin 3) := complexMomentum (constantThomasAxisPhase axis d τ) n i
  have ht (i j : Fin 3) : (Z i * (B i j : ℂ) * Z j).im =
      τ*(p i*(B i j*d j)) + τ*(p j*(B j i*d i)) := by
    rw [← hB i j]
    simp only [Z,complexMomentum,constantThomasAxisPhase,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re,Complex.add_im,Complex.add_re,p]
    ring
  have hsum : (∑ i, ∑ j, p i*(B i j*d j)) = p axis := by
    simp_rw [← Finset.mul_sum,hd]
    simp [mul_ite]
  have hswap : (∑ i, ∑ j, p j*(B j i*d i)) = p axis := by
    rw [Finset.sum_comm]
    exact hsum
  have hscaled (f : Fin 3 → Fin 3 → ℝ) :
      (∑ i, ∑ j, τ*f i j) = τ*∑ i, ∑ j, f i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  change ((∑ i, ∑ j, Z i*(B i j : ℂ)*Z j)-(E : ℂ)).im = _
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.im_sum,ht,Finset.sum_add_distrib]
  rw [hscaled,hscaled,hsum,hswap]
  simp only [p,ite_true]
  ring

theorem constantThomasAxis_symbol_lower (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (axis : Fin 3) (d : Phase) (hd : ∀ i, (∑ j, B i j * d j) = if i = axis then 1 else 0)
    (τ E : ℝ) (n : Index) :
    2*Real.pi*|τ| ≤ ‖complexConstantSymbol B (constantThomasAxisPhase axis d τ) n - (E : ℂ)‖ := by
  have hold : (1 : ℤ) ≤ |2*n axis+1| := by
    have hn : 2*n axis+1 ≠ 0 := by omega
    have hh := abs_pos.mpr hn
    omega
  have hodd : (1 : ℝ) ≤ |2*(n axis : ℝ)+1| := by exact_mod_cast hold
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [constantThomasAxis_symbol_im B hB axis d hd,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),abs_of_pos Real.pi_pos]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hodd (show 0 ≤ 2*Real.pi*|τ| by positivity)

/-- A modewise odd imaginary momentum absorbs an arbitrary bounded
potential of norm strictly below its uniform lower bound. -/
theorem constantThomasAxis_injective_potential (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (axis : Fin 3) (d : Phase)
    (hd : ∀ i, (∑ j, B i j*d j) = if i = axis then 1 else 0)
    (W : CellL2 →L[ℂ] CellL2) (E τ : ℝ) (hτ : ‖W‖ < 2*Real.pi*|τ|) :
    Function.Injective (complexPencilWithPotential (constantTensor B hB).field
      (constantTensor B hB).boundedField E W (constantThomasAxisPhase axis d τ)) := by
  let A := constantTensor B hB
  let z := constantThomasAxisPhase axis d τ
  let P := complexPencilWithPotential A.field A.boundedField E W z
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro u hu
  change P u = 0 at hu
  obtain ⟨T,hT,hTU⟩ := fourier_perturbation_norm_le W
  let f := formGraphValue 0 u
  apply formGraph_zero_of_value_zero 0 u
  change f = 0
  apply mFourierBasis.repr.injective
  rw [map_zero]
  refine eq_zero_of_diagonal_and_bounded_perturbation
    (fun n => complexConstantSymbol B z n - (E : ℂ)) (2*Real.pi*|τ|)
    (constantThomasAxis_symbol_lower B hB axis d hd τ E) T (hT.trans_lt hτ) _ ?_
  intro n
  have he : inner ℂ (fourierGraphMode n) (P u) = 0 := by rw [hu,inner_zero_right]
  change inner ℂ (fourierGraphMode n)
    (complexPencilWithPotential (constantTensor B hB).field (constantTensor B hB).boundedField E W z u) = 0 at he
  rw [inner_complexPencilWithPotential,constantTensor_inner_complexFormPencil,
    fourierGraphMode_value,← HilbertBasis.repr_apply_apply] at he
  rw [hTU f]
  change _ = -(mFourierBasis.repr (W f) n)
  rw [mFourierBasis_repr]
  exact eq_neg_of_add_eq_zero_left he

/-- A constant block diagonal principal matrix has a transverse complex
witness, with the zero axial coordinate fixed throughout. -/
theorem exists_complex_transverse_witness (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (B₀ : 0 < B 0 0)
    (hblock : ∀ j, j ≠ 0 → B 0 j = 0)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) {axis : Fin 3} (haxis : axis ≠ 0) :
    ∃ d : Phase, d 0 = 0 ∧ ∃ τ > 0,
      constantThomasAxisPhase axis d τ 0 = 0 ∧
      Function.Injective (complexPencilWithPotential (constantTensor B hB).field
        (constantTensor B hB).boundedField E W (constantThomasAxisPhase axis d τ)) := by
  obtain ⟨d,hd⟩ := constantThomasAxisDirection_exists B hB a ha hell axis
  have h₀ : d 0 = 0 := by
    have he := hd 0
    have hs : (∑ j, B 0 j*d j) = B 0 0*d 0 := by
      apply Finset.sum_eq_single 0
      · intro j _ hj
        rw [hblock j hj,zero_mul]
      · simp
    rw [hs,ite_eq_right (Ne.symm haxis)] at he
    exact (mul_eq_zero.mp he).resolve_left B₀.ne'
  let τ := (‖W‖+1)/(2*Real.pi)
  have hp : 0 < 2*Real.pi := by positivity
  have hτ : 0 < τ := div_pos (by positivity) hp
  have hdom : ‖W‖ < 2*Real.pi*|τ| := by
    rw [abs_of_pos hτ,mul_comm,div_mul_cancel₀ _ hp.ne']
    linarith
  refine ⟨d,h₀,τ,hτ,?_,constantThomasAxis_injective_potential B hB axis d hd W E τ hdom⟩
  apply Complex.ext <;> simp [constantThomasAxisPhase,h₀,Ne.symm haxis]

end PeriodicAcoustic.Class37
