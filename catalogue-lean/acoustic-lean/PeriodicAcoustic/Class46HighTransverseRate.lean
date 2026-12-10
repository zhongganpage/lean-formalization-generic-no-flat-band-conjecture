import PeriodicAcoustic.Class42WoundAxialRegularity
import PeriodicAcoustic.Class39ShellMatrix
import PeriodicAcoustic.FourierCompactness
import PeriodicAcoustic.UniformBoundedPotentialAxial
import Mathlib.Algebra.Order.Round

/-! A high transverse Fourier gap in an axial perturbation gives a
quantitative physical norm-resolvent estimate. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class46

open Class39 Class42

attribute [local instance] circleHaarMeasureSpace

private def centeredModes (k : Phase) (K : ℕ) : Finset Index :=
  (modeCube K).map (Equiv.addLeft (fun j => round (-k j/(2*Real.pi)) : Index)).toEmbedding

private theorem centeredModes_floor (k : Phase) (K : ℕ) (n : Index)
    (hn : n ∉ centeredModes k K) :
    (2*Real.pi*((K : ℝ)+1/2))^2 ≤ modeWeight k n := by
  let c : Index := fun j => round (-k j/(2*Real.pi))
  let k' : Phase := fun j => k j+2*Real.pi*(c j : ℝ)
  have hπ : 0 < 2*Real.pi := by positivity
  have hk' (j : Fin 3) : |k' j| ≤ Real.pi := by
    have h := abs_sub_round (-k j/(2*Real.pi))
    have hEq : k' j = (2*Real.pi)*(-(-k j/(2*Real.pi) - (c j : ℝ))) := by
      dsimp only [k']
      (field_simp; ring)
    rw [hEq,abs_mul,abs_of_pos hπ,abs_neg]
    exact (mul_le_mul_of_nonneg_left h hπ.le).trans_eq (by ring)
  have hn' : n-c ∉ modeCube K := by
    intro h
    apply hn
    exact Finset.mem_map.mpr ⟨n-c,h,by change c+(n-c)=n; abel⟩
  have he : modeWeight k' (n-c) = modeWeight k n := by
    unfold modeWeight
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [momentum,k',Pi.sub_apply,Int.cast_sub]
    congr 1
    push_cast
    ring
  exact (outside_modeCube_floor K k' hk' (n-c) hn').trans_eq he

private theorem transverse_diff_le_of_centeredModes {k : Phase} {K : ℕ} {m n : Index}
    (hm : m ∈ centeredModes k K) (hn : n ∈ centeredModes k K) (j : Fin 2) :
    |(m-n) j.succ| ≤ 2*(K : ℤ) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hm
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hn
  have h1 : -(K : ℤ) ≤ u j.succ ∧ u j.succ ≤ K := by
    simpa only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc] using
      (Fintype.mem_piFinset.mp hu j.succ)
  have h2 : -(K : ℤ) ≤ v j.succ ∧ v j.succ ≤ K := by
    simpa only [modeCube,Fintype.mem_piFinset,Finset.mem_Icc] using
      (Fintype.mem_piFinset.mp hv j.succ)
  change |(_ + u j.succ)-(_ + v j.succ)| ≤ _
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem axialCutoff_norm_le (S : Finset Index) (f : CellL2) :
    ‖fourierPolynomial S (mFourierCoeff f)‖ ≤ ‖f‖ := by
  have hEq : fourierPolynomial S (mFourierCoeff f) = finiteFourierShellProjection S f :=
    (finiteFourierShellProjection_expand S f).symm
  rw [hEq,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    finiteFourierShellProjection_norm_sq,← mass_eq_norm f,mass]
  exact (hasSum_sq_mFourierCoeff f).summable.sum_le_tsum S (fun n _ => sq_nonneg _)

private theorem centeredModes_error {k : Phase} (K : ℕ) (u : FormVector k)
    {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ i, ‖u.grad i‖ ≤ C) :
    ‖u.val-fourierPolynomial (centeredModes k K) (mFourierCoeff u.val)‖ ≤ C/((K : ℝ)+1) := by
  let S := centeredModes k K
  let W := (2*Real.pi*((K : ℝ)+1/2))^2
  let e := ‖u.val-fourierPolynomial S (mFourierCoeff u.val)‖
  have hp := gradient_parseval k u.val u.grad u.grad_coeff
  have hE := exterior_mass_bound k S (mFourierCoeff u.val) W (centeredModes_floor k K)
    (hasSum_sq_mFourierCoeff u.val).summable hp.summable
  rw [← fourier_truncation_error,kinetic,hp.tsum_eq] at hE
  have hG : (∑ i, ‖u.grad i‖^2) ≤ 3*C^2 := by
    calc
      _ ≤ ∑ _ : Fin 3, C^2 := Finset.sum_le_sum (fun i _ =>
        (sq_le_sq₀ (norm_nonneg _) hC).2 (hgrad i))
      _ = _ := by simp
  have hNorm (f : CellL2) : (∫ x : Cell, ‖f x‖^2) = ‖f‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner f f)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp_rw [hNorm] at hE
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hW : 4*((K : ℝ)+1)^2 ≤ W := by
    have h : 2*((K : ℝ)+1) ≤ 2*Real.pi*((K : ℝ)+1/2) := by
      nlinarith only [mul_nonneg (show 0 ≤ Real.pi-2 by linarith [Real.two_le_pi]) hK,
        Real.two_le_pi,hK]
    simpa only [W,mul_pow,show (2 : ℝ)^2 = 4 by norm_num] using
      (sq_le_sq₀ (by positivity) (by positivity)).2 h
  have hB := (mul_le_mul_of_nonneg_right hW (sq_nonneg e)).trans (hE.trans hG)
  change e ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) hC).mp
  rw [mul_pow]
  nlinarith only [hB,sq_nonneg C]

private theorem potential_modes (d : Cell → ℝ) (hd : BoundedPotential d) (m n : Index) :
    inner ℂ (mFourierBasis m) (potentialOperator d hd (mFourierBasis n)) =
      mFourierCoeff (fun x => (d x : ℂ)) (m-n) := by
  rw [← HilbertBasis.repr_apply_apply,mFourierBasis_repr]
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [potentialOperator_ae d hd (mFourierBasis n),
    coeFn_mFourierLp (d := Fin 3) 2 n] with x hx hn
  change mFourier (-m) x * potentialOperator d hd (mFourierBasis n) x =
    mFourier (-(m-n)) x * (d x : ℂ)
  rw [hx,coe_mFourierBasis,hn,show -(m-n) = -m+n by abel,mFourier_add]
  ring

private theorem potential_cutoffs_zero {k : Phase} (K : ℕ) (d : Cell → ℝ)
    (hd : BoundedPotential d)
    (hgap : ∀ n : Index, (∀ j : Fin 2, |n j.succ| ≤ 2*(K : ℤ)) →
      mFourierCoeff (fun x => (d x : ℂ)) n = 0) (u v : CellL2) :
    let S := centeredModes k K
    inner ℂ (fourierPolynomial S (mFourierCoeff v))
      (potentialOperator d hd (fourierPolynomial S (mFourierCoeff u))) = 0 := by
  dsimp only [fourierPolynomial]
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro m hm
  rw [map_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro n hn
  rw [map_smul,inner_smul_left,inner_smul_right,potential_modes,
    hgap (m-n) (transverse_diff_le_of_centeredModes hm hn)]
  simp

private theorem pairing_highTransverse_le {k : Phase} (K : ℕ) (d : Cell → ℝ)
    (hd : BoundedPotential d) {D : ℝ} (hD : 0 ≤ D) (hdCap : ∀ᵐ x : Cell, |d x| ≤ D)
    (hgap : ∀ n : Index, (∀ j : Fin 2, |n j.succ| ≤ 2*(K : ℤ)) →
      mFourierCoeff (fun x => (d x : ℂ)) n = 0) (u v : FormVector k) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : ‖u.val‖ ≤ b) (hv : ‖v.val‖ ≤ c)
    (huG : ∀ i, ‖u.grad i‖ ≤ b) (hvG : ∀ i, ‖v.grad i‖ ≤ c) :
    ‖inner ℂ v.val (potentialOperator d hd u.val)‖ ≤ 2*D*c*b/((K : ℝ)+1) := by
  let S := centeredModes k K
  let U := fourierPolynomial S (mFourierCoeff u.val)
  let V := fourierPolynomial S (mFourierCoeff v.val)
  let T := potentialOperator d hd
  have hT (f : CellL2) : ‖T f‖ ≤ D*‖f‖ := T.le_of_opNorm_le
    (potentialOperator_norm_le_of_ae_bound _ _ hD hdCap) f
  have hV : ‖V‖ ≤ c := (axialCutoff_norm_le S v.val).trans hv
  have hUe : ‖u.val-U‖ ≤ b/((K : ℝ)+1) := centeredModes_error K u hb huG
  have hVe : ‖v.val-V‖ ≤ c/((K : ℝ)+1) := centeredModes_error K v hc hvG
  have hzero : inner ℂ V (T U) = 0 := potential_cutoffs_zero K d hd hgap _ _
  have hsplit : inner ℂ v.val (T u.val) =
      inner ℂ (v.val-V) (T u.val) + inner ℂ V (T (u.val-U)) := by
    rw [inner_sub_left,map_sub,inner_sub_right,hzero,sub_zero]
    ring
  have hB (x y : CellL2) : ‖inner ℂ x (T y)‖ ≤ ‖x‖*(D*‖y‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hT y) (norm_nonneg x))
  have hC₁ := mul_le_mul hVe (mul_le_mul_of_nonneg_left hu hD)
    (mul_nonneg hD (norm_nonneg u.val)) (by positivity : 0 ≤ c/((K : ℝ)+1))
  have hC₂ := mul_le_mul hV (mul_le_mul_of_nonneg_left hUe hD)
    (mul_nonneg hD (norm_nonneg (u.val-U))) hc
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add ((hB _ _).trans hC₁) ((hB _ _).trans hC₂)).trans_eq
    (by ring))

private theorem potential_add_eq (d e : Cell → ℝ) (hd : BoundedPotential d)
    (he : BoundedPotential e) (hde : BoundedPotential (d+e)) :
    potentialOperator (d+e) hde = potentialOperator d hd+potentialOperator e he := by
  ext f : 1
  apply Lp.ext
  filter_upwards [potentialOperator_ae _ hde f,potentialOperator_ae _ hd f,
    potentialOperator_ae _ he f,Lp.coeFn_add (potentialOperator d hd f)
      (potentialOperator e he f)] with x hdeX hdX heX hAdd
  change (potentialOperator (d+e) hde f) x =
    (potentialOperator d hd f+potentialOperator e he f) x
  rw [hdeX,hAdd]
  change ((d x+e x : ℝ) : ℂ)*f x =
    (potentialOperator d hd f) x+(potentialOperator e he f) x
  rw [hdX,heX,Complex.ofReal_add,add_mul]

set_option maxHeartbeats 2400000 in
/-- If the high-frequency part of an axial replacement has no Fourier
coefficients in the transverse Euclidean ball of radius (N), it
changes the physical resolvent by at most (CD/N), where (D)
bounds that part. An additional bounded residual of size (R) costs
at most (CR). The constant uses only the common conductivity floor
and axial Lipschitz bound, and works on the whole real phase space. -/
theorem exists_fibreResolvent_rate_of_highTransverse_labels
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ (A B : Field) (hA : BoundedField A) (hB : BoundedField B),
      (∀ x i j, A x i j = A x j i) →
      ∀ (hellA : RealElliptic A a) (hellB : RealElliptic B a),
      AxialEntryLipschitz A L → AxialEntryLipschitz B L →
      ∀ (d e : Cell → ℝ) (_hd : BoundedPotential d) (_he : BoundedPotential e)
        (D R : ℝ), 0 ≤ D → 0 ≤ R →
        (∀ᵐ x : Cell, |d x| ≤ D) → (∀ᵐ x : Cell, |e x| ≤ R) →
        (∀ x i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x+e x else 0)) →
        ∀ (N : ℕ), 0 < N →
          (∀ n : Index, (∑ j : Fin 2, ((n j.succ : ℤ) : ℝ)^2) ≤ (N : ℝ)^2 →
            mFourierCoeff (fun x => (d x : ℂ)) n = 0) →
          ∀ k : Phase, ‖fibreResolvent A hA a ha hellA k-fibreResolvent B hB a ha hellB k‖ ≤
            C*D/(N : ℝ)+C*R := by
  let b := (1+L/min 1 a)/min 1 a
  have hb : 0 ≤ b := div_nonneg (by positivity) (le_min zero_le_one ha.le)
  refine ⟨8*b^2,by positivity,?_⟩
  intro A B hA hB hs hellA hellB hLipA hLipB d e hd he D R hD hR hCapD hCapR hReplace N hN hgap k
  let K := N/4
  have hK₀ : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hKle : 4*(K : ℝ) ≤ N := by exact_mod_cast (show 4*K ≤ N by omega)
  have hNK : (N : ℝ) ≤ 4*((K : ℝ)+1) := by
    exact_mod_cast (show N ≤ 4*(K+1) by omega)
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hGapK (n : Index) (h : ∀ j : Fin 2, |n j.succ| ≤ 2*(K : ℤ)) :
      mFourierCoeff (fun x => (d x : ℂ)) n = 0 := by
    apply hgap
    have hi (j : Fin 2) : |(n j.succ : ℝ)| ≤ 2*(K : ℝ) := by exact_mod_cast h j
    calc
      _ ≤ ∑ _ : Fin 2, (2*(K : ℝ))^2 := Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (n j.succ : ℝ)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hi j)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        nlinarith only [(sq_le_sq₀ (by positivity) hN'.le).2 hKle,sq_nonneg (K : ℝ)]
  have hde : BoundedPotential (d+e) := ⟨hd.measurable.add he.measurable,D+R,by
    filter_upwards [hCapD,hCapR] with x hx hy
    exact (abs_add_le (d x) (e x)).trans (add_le_add hx hy)⟩
  apply fibreResolvent_axialReplacement_opNorm_le A B hA hB hs ha ha hellA hellB
    (d+e) hde hReplace k (by positivity)
  intro f g u v hu hv
  obtain ⟨u',heu,hU,hUG⟩ := axialResolventRegularity_of_axialEntryLipschitz hB ha hellB hL hLipB k f u hu
  obtain ⟨v',hev,hV,hVG⟩ := axialResolventRegularity_of_axialEntryLipschitz hA ha hellA hL hLipA k g v hv
  rw [← heu,← hev,potential_add_eq d e hd he hde,add_apply,inner_add_right]
  have hHigh := pairing_highTransverse_le K d hd hD hCapD hGapK u' v'
    (mul_nonneg hb (norm_nonneg f)) (mul_nonneg hb (norm_nonneg g)) hU hV hUG hVG
  have hLow : ‖inner ℂ v'.val (potentialOperator e he u'.val)‖ ≤
      (b*‖g‖)*(R*(b*‖f‖)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hV
      (((potentialOperator e he).le_of_opNorm_le
        (potentialOperator_norm_le_of_ae_bound e he hR hCapR) u'.val).trans
        (mul_le_mul_of_nonneg_left hU hR)) (norm_nonneg _) (mul_nonneg hb (norm_nonneg g)))
  have hRate : 2*D/((K : ℝ)+1) ≤ 8*D/(N : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hN').2
    nlinarith only [mul_le_mul_of_nonneg_left hNK (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD)]
  have hRate' : 2*D/((K : ℝ)+1)+R ≤ 8*D/(N : ℝ)+8*R :=
    add_le_add hRate (by linarith only [hR])
  refine (norm_add_le _ _).trans ((add_le_add hHigh hLow).trans ?_)
  calc
    _ = (2*D/((K : ℝ)+1)+R)*(b^2*‖g‖*‖f‖) := by ring
    _ ≤ (8*D/(N : ℝ)+8*R)*(b^2*‖g‖*‖f‖) := by gcongr
    _ = _ := by ring

end PeriodicAcoustic.Class46
