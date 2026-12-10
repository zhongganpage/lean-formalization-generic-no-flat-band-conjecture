import PeriodicAcoustic.Class44PhysicalShellBlockAverage
import PeriodicAcoustic.Class44RowRatio
import PeriodicAcoustic.Class44UniformPhysicalRankEnvelope

/-! Uniform shell suppression for physical layered multipliers. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

/-- Every sufficiently large Fourier shift has squared block average
at most a constant times its size to the power -1/3. The constant is
uniform over energies and admissible axial padding. A common bound
for the row value and its first vertical momentum enters quadratically. -/
theorem exists_layeredPhysicalShellHop_average_le
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L a : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ C ≥ 0, ∃ H₀ ≥ 1, ∀ n : ℤ, H₀ ≤ |(n:ℝ)| → ∀ E ≥ 0,
      ∀ (d : ℝ), 0 ≤ d → ∀ (hell : RealElliptic
        (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
      E+L < d*(2*Real.pi)^2 →
      ∀ (e : Cell → ℂ) (he : SmoothPeriodicScalar e),
      (∀ (i : Fin 3), i ≠ 2 → ∀ x t, e (x+coordinateShift i t) = e x) →
      ∀ cap ≥ 0, (∀ x, ‖e x‖ ≤ cap) → (∀ x, ‖scalarMomentum 2 e x‖ ≤ cap) →
      let p := 2*Real.pi
      let G := layeredTransverseMatrix B 0 F
      let A := stationaryField (fun _ => d) G 0
      let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
      let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
      let P (b : ℝ × ℝ) (m : ℤ) := physicalChannelShell A hA a ha hell hs
        (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m
      let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
      let μ : Measure (ℝ × ℝ) :=
        (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
      ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
        (∀ b ∈ Ioc 0 p ×ˢ Ioc 0 p,
          (∑' m : ℤ, ENNReal.ofReal (shellHilbertSchmidtSq (P b m) (P b (m+n)) M)) ≤ f b) ∧
        (∫⁻ b, f b ∂μ) ≤ ENNReal.ofReal (C*|(n:ℝ)|^(-(1/3:ℝ))*cap^2) := by
  obtain ⟨A,C,Klo,Khi,H₀,hA,hC,hKlo,hKhi,hH₀,hRank⟩ :=
    exists_uniform_layeredPhysicalRank_envelope F B hF hB hFs hBs hFlo hFbounds
      hBmin hBbounds hL hG hGsym hG₀
  obtain ⟨Q,hQ,hRatio⟩ := exists_layeredRowRatio_momentum_bounds B hBs
    (fun z => hBmin.trans_le (hBbounds z).1)
  let p := 2*Real.pi
  have hp : 0 < p := by dsimp only [p]; positivity
  have hFhi : 0 ≤ Fhi := hFlo.le.trans ((hFbounds 0).1.trans (hFbounds 0).2)
  let K := (2*L*Q+2*Fhi*(2*Q)/Real.sqrt a)/(2*p)
  let Btot := max Klo Khi
  refine ⟨K^2*C+Btot, add_nonneg (mul_nonneg (sq_nonneg _) hC) (hKlo.trans (le_max_left _ _)),
    H₀,hH₀,?_⟩
  intro n hn E hE d hd hell hPad e he heinv cap hcap he₀ he₁
  let H := |(n:ℝ)|
  let D := H^(1/5:ℝ)
  let T := H^(-(1/3:ℝ))
  have hH1 : 1 ≤ H := hH₀.trans hn
  have hH : 0 < H := zero_lt_one.trans_le hH1
  have hT : 0 ≤ T := Real.rpow_nonneg hH.le _
  have hn₀ : n ≠ 0 := by
    intro h
    simp [H,h] at hH
  have hD : 0 < D := Real.rpow_pos_of_pos hH _
  obtain ⟨R, hR, hDom, hTotal, hSmall⟩ := hRank n hn E hE
  have hRestr :
      (if E ≤ A*H^2 then Klo*T else Khi*H^(-(4/5:ℝ))) ≤ Btot*T := by
    split
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT
    · exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num))
        (Real.rpow_nonneg hH.le _) (hKlo.trans (le_max_left _ _))
  let h (x : Cell) := e x/(B (x 2) : ℂ)
  obtain ⟨hs,hFrac,hInv,hNorm⟩ := hRatio e he
  have hHcap (x : Cell) : ‖h x‖ ≤ Q*cap :=
    (hNorm x).1.trans (mul_le_mul_of_nonneg_left (he₀ x) hQ)
  have hDcap (x : Cell) : ‖scalarMomentum 2 h x‖ ≤ 2*Q*cap := by
    rw [show 2*Q*cap = Q*(2*cap) by ring]
    exact (hNorm x).2.trans (mul_le_mul_of_nonneg_left (by linarith only [he₀ x,he₁ x]) hQ)
  let G := layeredTransverseMatrix B 0 F
  let A₁ := stationaryField (fun _ => d) G 0
  let hA₁ := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  have hArow (x : Cell) : A₁ x 1 1 = B (x 2) := by
    change paddedTransverseMatrix d (G (transversePoint x))
      (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  have hAlast (x : Cell) : A₁ x 2 2 = F (x 2) := by
    change paddedTransverseMatrix d (G (transversePoint x))
      (1 : Fin 2).succ (1 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  have hFcap : ‖fieldEntryCLM A₁ hA₁ 2 2‖ ≤ Fhi := by
    apply fieldEntryCLM_norm_le_of_ae_bound _ _ _ _ hFhi
    exact Filter.Eventually.of_forall (fun x => by
      have h₀ := (hFbounds (x 2)).1
      rw [hAlast x, abs_of_nonneg (hFlo.le.trans h₀)]
      exact (hFbounds (x 2)).2)
  have hEnv := physicalShellBlockMajorant_of_rankEnvelope A₁ hA₁ a ha hell
    (stationaryField_symmetric (fun _ => d) G 0 hGsym)
    (stationary_layered_diagonal B F d) h e hs he
    (fun x => by rw [hArow x]; exact hFrac x)
    (fun i hi x t => hInv i hi x t (heinv i hi x t))
    n hn₀ E hL (add_nonneg hE hL) hD hHcap hDcap hFcap
    R hR (ENNReal.ofReal C) (ENNReal.ofReal (Btot*T))
  obtain ⟨hMeas,hPoint,hIntegral⟩ := hEnv (fun m b hb => hDom d a hd ha hell hPad m b hb.2) hTotal
    (hSmall.trans (ENNReal.ofReal_le_ofReal hRestr))
  have hOut : ((2*L*Q+2*Fhi*(2*Q)/Real.sqrt a)/(2*p*D))^2 ≤ K^2*T := by
    rw [show (2*L*Q+2*Fhi*(2*Q)/Real.sqrt a)/(2*p*D) = K/D by
      dsimp only [K]
      field_simp [hp.ne',hD.ne']]
    rw [div_pow, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    dsimp only [D,T]
    rw [← Real.rpow_two (H^(1/5:ℝ)), ← Real.rpow_mul hH.le, ← Real.rpow_neg hH.le]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
  have hOutScaled :
      ((2*L*(Q*cap)+2*Fhi*(2*Q*cap)/Real.sqrt a)/(2*p*D))^2 ≤ K^2*T*cap^2 := by
    rw [show (2*L*(Q*cap)+2*Fhi*(2*Q*cap)/Real.sqrt a)/(2*p*D) =
      ((2*L*Q+2*Fhi*(2*Q)/Real.sqrt a)/(2*p*D))*cap by ring, mul_pow]
    exact mul_le_mul_of_nonneg_right hOut (sq_nonneg cap)
  have hMul : ‖smoothL2Mul e he‖ ≤ cap := smoothL2Mul_opNorm_le_of_pointwise e he hcap he₀
  have hMul₂ : ENNReal.ofReal (‖smoothL2Mul e he‖^2) ≤ ENNReal.ofReal (cap^2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hMul 2)
  refine ⟨_,hMeas,hPoint,hIntegral.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal (K^2*T*cap^2)*ENNReal.ofReal C +
        ENNReal.ofReal (cap^2)*ENNReal.ofReal (Btot*T) := by gcongr
    _ = ENNReal.ofReal ((K^2*C+Btot)*T*cap^2) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ K^2*T*cap^2),
        ← ENNReal.ofReal_mul (sq_nonneg cap),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The actual shell block average is controlled by one bounded weight for
every integer shift. It vanishes as the absolute shift tends to infinity.
The weight is independent of the row, energy, and admissible axial padding. -/
theorem exists_layeredPhysicalShellHop_weight
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L a : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ w : ℤ → ℝ, (∀ n, 0 ≤ w n) ∧ (∃ C, ∀ n, w n ≤ C) ∧ Tendsto w cofinite (𝓝 0) ∧
      ∀ n : ℤ, ∀ E ≥ 0, ∀ (d : ℝ), 0 ≤ d → ∀ (hell : RealElliptic
        (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
      E+L < d*(2*Real.pi)^2 →
      ∀ (e : Cell → ℂ) (he : SmoothPeriodicScalar e),
      (∀ (i : Fin 3), i ≠ 2 → ∀ x t, e (x+coordinateShift i t) = e x) →
      ∀ cap ≥ 0, (∀ x, ‖e x‖ ≤ cap) → (∀ x, ‖scalarMomentum 2 e x‖ ≤ cap) →
      let p := 2*Real.pi
      let G := layeredTransverseMatrix B 0 F
      let A := stationaryField (fun _ => d) G 0
      let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
      let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
      let P (b : ℝ × ℝ) (m : ℤ) := physicalChannelShell A hA a ha hell hs
        (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m
      let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
      let μ : Measure (ℝ × ℝ) :=
        (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
      ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
        (∀ b ∈ Ioc 0 p ×ˢ Ioc 0 p,
          (∑' m : ℤ, ENNReal.ofReal (shellHilbertSchmidtSq (P b m) (P b (m+n)) M)) ≤ f b) ∧
        (∫⁻ b, f b ∂μ) ≤ ENNReal.ofReal (w n*cap^2) := by
  obtain ⟨C,hC,H₀,hH₀,hDecay⟩ := exists_layeredPhysicalShellHop_average_le F B hF hB hFs hBs
    hFlo hFbounds hBmin hBbounds hL ha hG hGsym hG₀
  obtain ⟨R,C₀,hC₀,hRm,hRp,hRi⟩ := exists_uniform_layeredPhysicalRank_majorant F B hF hB hFs hBs
    hFlo hFbounds hBmin hBbounds hL hG hGsym hG₀
  let w (n : ℤ) := if H₀ ≤ |(n:ℝ)| then C*|(n:ℝ)|^(-(1/3:ℝ)) else C₀
  refine ⟨w,?_,⟨max C C₀,?_⟩,?_,?_⟩
  · intro n
    by_cases hn : H₀ ≤ |(n:ℝ)|
    · simpa only [w, ite_eq_left hn] using mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
    · simpa only [w, ite_eq_right hn] using hC₀
  · intro n
    by_cases hn : H₀ ≤ |(n:ℝ)|
    · have hOne : |(n:ℝ)|^(-(1/3:ℝ)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le (hH₀.trans hn) (by norm_num)).trans_eq (Real.rpow_zero _)
      simpa only [w, ite_eq_left hn] using
        (mul_le_of_le_one_right hC hOne).trans (le_max_left C C₀)
    · simpa only [w, ite_eq_right hn] using le_max_right C C₀
  · have hn : Tendsto (fun n : ℤ => |(n:ℝ)|) cofinite atTop := by
      refine tendsto_atTop.mpr (fun t => ?_)
      obtain ⟨m,hm⟩ := exists_nat_ge t
      apply mem_of_superset (Set.finite_Icc (-(m:ℤ)) (m:ℤ)).compl_mem_cofinite
      intro n hn
      refine hm.trans (le_of_not_gt (fun hb => hn ?_))
      obtain ⟨hlo,hhi⟩ := abs_lt.mp hb
      exact ⟨by exact_mod_cast hlo.le, by exact_mod_cast hhi.le⟩
    have hlim : Tendsto (fun n : ℤ => C*|(n:ℝ)|^(-(1/3:ℝ))) cofinite (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (show 0 < (1/3:ℝ) by norm_num)).comp hn).const_mul C
    apply hlim.congr'
    filter_upwards [tendsto_atTop.mp hn H₀] with n hh
    simp only [w, ite_eq_left hh]
  · intro n E hE d hd hell hPad e he heinv cap hcap he₀ he₁
    by_cases hn : H₀ ≤ |(n:ℝ)|
    · simpa only [w, ite_eq_left hn] using hDecay n hn E hE d hd hell hPad e he heinv cap hcap he₀ he₁
    · let p := 2*Real.pi
      let G := layeredTransverseMatrix B 0 F
      let A := stationaryField (fun _ => d) G 0
      let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
      let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
      let R' (m : ℤ) (b : ℝ × ℝ) := R E (b.1+p*(m:ℝ),b.2)
      have hR' (m : ℤ) : Measurable (R' m) :=
        (hRm E).comp ((measurable_fst.add measurable_const).prodMk measurable_snd)
      have hEnv := physicalShellBlockMajorant_of_totalRank A hA a ha hell hs e he n E L
        R' hR' (ENNReal.ofReal C₀)
      obtain ⟨hMeas,hPoint,hIntegral⟩ := hEnv (fun m b hb => by
        have hlast : (![b.1,b.2] : TransversePhase) 1 ∈ Ioc 0 p := hb.2
        simpa only [R', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
          hRp E hE ![b.1,b.2] hlast m d hd a ha hell hPad) (hRi E hE)
      refine ⟨_,hMeas,hPoint,hIntegral.trans ?_⟩
      have hMul := smoothL2Mul_opNorm_le_of_pointwise e he hcap he₀
      have hMul₂ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hMul 2)
      calc
        _ ≤ ENNReal.ofReal (cap^2)*ENNReal.ofReal C₀ := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg cap), mul_comm (cap^2)]
          simp only [w, ite_eq_right hn]

end PeriodicAcoustic.Class44
