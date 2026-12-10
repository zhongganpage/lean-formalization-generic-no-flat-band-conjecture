import PeriodicAcoustic.Class69SmoothScalarGraphMul

/-! A second-order Fourier graph is stable under smooth periodic
multiplication by iteration of the exact first-order Leibniz rule. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

def cellFreeKinetic (n : Index) : ℝ := ∑ j : Fin 3, (momentum 0 n j)^2

def CellFreeKineticDomain (f : CellL2) : Prop :=
  ∃ g : CellL2, ∀ n, mFourierCoeff g n = (cellFreeKinetic n:ℂ)*mFourierCoeff f n

theorem cellFreeKineticDomain_iff_summable (f : CellL2) :
    CellFreeKineticDomain f ↔ Summable (fun n => ‖(cellFreeKinetic n:ℂ)*mFourierCoeff f n‖^2) := by
  constructor
  · rintro ⟨g,hg⟩
    simpa only [← hg] using (hasSum_sq_mFourierCoeff g).summable
  · intro h
    exact ⟨synthesizeL2 _ h,fourierCoeff_synthesizeL2 _ _⟩

private theorem cellFreeKinetic_nonneg (n : Index) : 0 ≤ cellFreeKinetic n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sq_momentum_le_cellFreeKinetic (n : Index) (i : Fin 3) :
    (momentum 0 n i)^2 ≤ cellFreeKinetic n :=
  Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem exists_cellFreeKineticDomain_graph (f : CellL2) (hf : CellFreeKineticDomain f) :
    ∃ u : formGraph 0, formGraphValue 0 u = f := by
  have h := (hasSum_sq_mFourierCoeff f).summable.add ((cellFreeKineticDomain_iff_summable f).mp hf)
  have hg (i : Fin 3) : Summable fun n => ‖(momentum 0 n i:ℂ)*mFourierCoeff f n‖^2 := by
    apply h.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    have hK := sq_momentum_le_cellFreeKinetic n i
    have hK' : cellFreeKinetic n ≤ 1+(cellFreeKinetic n)^2 := by
      nlinarith only [sq_nonneg (cellFreeKinetic n-1)]
    rw [norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,← one_add_mul]
    exact mul_le_mul_of_nonneg_right (hK.trans hK') (sq_nonneg _)
  let u := formVectorOfFourier 0 (mFourierCoeff f) (hasSum_sq_mFourierCoeff f).summable hg
  refine ⟨(formGraphEquiv 0).symm u,?_⟩
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,show formGraphValue 0 ((formGraphEquiv 0).symm u) = u.val from rfl,
    u,formVectorOfFourier_val_coeff]

/-- Each momentum component of a second-order vector belongs to the
first-order physical graph. -/
theorem exists_cellFreeKineticDomain_gradientGraph
    (u : formGraph 0) (hu : CellFreeKineticDomain (formGraphValue 0 u)) (i : Fin 3) :
    ∃ w : formGraph 0, formGraphValue 0 w = formGraphGrad 0 i u := by
  let f := formGraphValue 0 u
  let g := formGraphGrad 0 i u
  have hgCoeff (n : Index) : mFourierCoeff g n = (momentum 0 n i:ℂ)*mFourierCoeff f n :=
    (mem_formGraph 0 _).mp u.property i n
  have hs := (cellFreeKineticDomain_iff_summable f).mp hu
  have hv (j : Fin 3) : Summable fun n => ‖(momentum 0 n j:ℂ)*mFourierCoeff g n‖^2 := by
    apply hs.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    rw [hgCoeff,norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,Complex.norm_real,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,sq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      rw [pow_two (cellFreeKinetic n)]
      exact mul_le_mul (sq_momentum_le_cellFreeKinetic n j) (sq_momentum_le_cellFreeKinetic n i)
        (sq_nonneg _) (cellFreeKinetic_nonneg n)) (sq_nonneg _)
  let w := formVectorOfFourier 0 (mFourierCoeff g) (hasSum_sq_mFourierCoeff g).summable hv
  refine ⟨(formGraphEquiv 0).symm w,?_⟩
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,show formGraphValue 0 ((formGraphEquiv 0).symm w) = w.val from rfl,
    w,formVectorOfFourier_val_coeff,g]

theorem cellFreeKineticDomain_of_gradientGraphs (u : formGraph 0)
    (w : Fin 3 → formGraph 0) (hw : ∀ i, formGraphValue 0 (w i) = formGraphGrad 0 i u) :
    CellFreeKineticDomain (formGraphValue 0 u) := by
  refine ⟨∑ i, formGraphGrad 0 i (w i),fun n => ?_⟩
  have h (i : Fin 3) : mFourierCoeff (formGraphGrad 0 i (w i)) n =
      (momentum 0 n i:ℂ)^2*mFourierCoeff (formGraphValue 0 u) n := by
    rw [show mFourierCoeff (formGraphGrad 0 i (w i)) n =
      (momentum 0 n i:ℂ)*mFourierCoeff (formGraphValue 0 (w i)) n from
        (mem_formGraph 0 _).mp (w i).property i n,hw,
      show mFourierCoeff (formGraphGrad 0 i u) n =
        (momentum 0 n i:ℂ)*mFourierCoeff (formGraphValue 0 u) n from (mem_formGraph 0 _).mp u.property i n]
    ring
  rw [← coefficientCLM_apply,map_sum]
  simp only [coefficientCLM_apply,h,cellFreeKinetic,Complex.ofReal_sum,Complex.ofReal_pow,Finset.sum_mul]

/-- A smooth multiplier preserves the full periodic second-order domain. -/
theorem CellFreeKineticDomain.smooth_mul {f : CellL2} (hf : CellFreeKineticDomain f)
    (V : C(Cell,ℂ)) (hV : SmoothPeriodicScalar V) : CellFreeKineticDomain (continuousScalarL2Mul V f) := by
  obtain ⟨u,hu⟩ := exists_cellFreeKineticDomain_graph f hf
  have hu' : CellFreeKineticDomain (formGraphValue 0 u) := hu.symm ▸ hf
  obtain ⟨v,hv,hvG⟩ := exists_smoothScalarGraphMultiplier V hV 0 u
  rw [← hu,← hv]
  have hExists (i : Fin 3) : ∃ w : formGraph 0, formGraphValue 0 w = formGraphGrad 0 i v := by
    obtain ⟨x,hx⟩ := exists_cellFreeKineticDomain_gradientGraph u hu' i
    obtain ⟨y,hy,_⟩ := exists_smoothScalarGraphMultiplier V hV 0 x
    let W : C(Cell,ℂ) := ⟨scalarMomentum i V,(smooth_scalarMomentum hV i).continuous⟩
    obtain ⟨z,hz,_⟩ := exists_smoothScalarGraphMultiplier W (smooth_scalarMomentum hV i) 0 u
    exact ⟨y+z,by rw [map_add,hy,hx,hz,hvG]⟩
  choose w hw using hExists
  exact cellFreeKineticDomain_of_gradientGraphs v w hw

end PeriodicAcoustic.Class69

