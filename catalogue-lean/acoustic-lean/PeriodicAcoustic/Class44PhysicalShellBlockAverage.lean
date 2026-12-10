import PeriodicAcoustic.Class44OutsideShellBound
import PeriodicAcoustic.Class44RankEnvelope

/-! For a fixed Fourier shift the physical block sum is controlled by
the total and restricted source rank integrals. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class43

private theorem ofReal_le_mul_of_rank {x B : ℝ} {r : ℕ} {R : ℝ≥0∞}
    (h : x ≤ (r : ℝ)*B) (hr : (r : ℝ≥0∞) ≤ R) :
    ENNReal.ofReal x ≤ ENNReal.ofReal B * R := by
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_comm] at he
  exact he.trans (by gcongr)

private theorem ae_mem_rawPhaseBox (p : ℝ) :
    ∀ᵐ b ∂(volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)),
      b ∈ Ioc 0 p ×ˢ Ioc 0 p := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

/-- The multiplier norm times the total rank envelope gives a
measurable upper bound on the squared Hilbert–Schmidt sum. -/
theorem physicalShellBlockMajorant_of_totalRank
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i)
    (e : Cell → ℂ) (he : SmoothPeriodicScalar e) (n : ℤ) (E L : ℝ)
    (R : ℤ → ℝ × ℝ → ℝ≥0∞) (hR : ∀ m, Measurable (R m)) (total : ℝ≥0∞) :
    let p := 2*Real.pi
    let k (b : ℝ × ℝ) := linkedPhase ![b.1,b.2] 0 0
    let P (b : ℝ × ℝ) (m : ℤ) :=
      physicalChannelShell A hA a ha hell hAs (k b) (E-L) (E+L) m
    let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
    let B := ENNReal.ofReal (‖smoothL2Mul e he‖^2)
    let f (b : ℝ × ℝ) := B*(∑' m : ℤ, R m b)
    (∀ (m : ℤ) (b : ℝ × ℝ), b ∈ Ioc 0 p ×ˢ Ioc 0 p →
      (Module.finrank ℂ (P b m) : ℝ≥0∞) ≤ R m b) →
    (∫⁻ b, ∑' m : ℤ, R m b ∂μ) ≤ total →
    Measurable f ∧
      (∀ b ∈ Ioc 0 p ×ˢ Ioc 0 p,
        (∑' m : ℤ, ENNReal.ofReal (shellHilbertSchmidtSq (P b m) (P b (m+n)) M)) ≤ f b) ∧
      (∫⁻ b, f b ∂μ) ≤ B*total := by
  intro p k P M μ B f hRank hTotal
  have hSource : Measurable (fun b : ℝ × ℝ => ∑' m : ℤ, R m b) := Measurable.tsum hR
  refine ⟨measurable_const.mul hSource,?_,?_⟩
  · intro b hb
    change _ ≤ B*(∑' m : ℤ, R m b)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro m
    refine ofReal_le_mul_of_rank ?_ (hRank m b hb)
    apply shellHilbertSchmidtSq_le_of_pairing (P b m) (P b (m+n)) M
      (norm_nonneg (smoothL2Mul e he))
    intro u _ v _
    calc
      ‖inner ℂ v (M u)‖ ≤ ‖v‖ * ‖M u‖ := norm_inner_le_norm v (M u)
      _ ≤ ‖v‖ * (‖smoothL2Mul e he‖ * ‖u‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        dsimp only [M,ContinuousLinearMap.comp_apply]
        simpa only [characterL2Mul_norm_eq] using
          (smoothL2Mul e he).le_opNorm (characterL2Mul (firstChannelCharacter n) u)
      _ = ‖smoothL2Mul e he‖ * ‖v‖ * ‖u‖ := by ring
  · change (∫⁻ b, B*(∑' m : ℤ, R m b) ∂μ) ≤ B*total
    rw [lintegral_const_mul _ hSource]
    gcongr

set_option maxHeartbeats 1000000 in
/-- The two rank integrals give a measurable upper bound for the
actual squared Hilbert–Schmidt sum at a nonzero shift. The exterior
coefficient comes from the commutator estimate. -/
theorem physicalShellBlockMajorant_of_rankEnvelope
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (n : ℤ) (hn : n ≠ 0) (E : ℝ) {L D : ℝ}
    (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hD : 0 < D)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax)
    (hDeriv : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax)
    (R : ℤ → ℝ × ℝ → ℝ≥0∞) (hR : ∀ m, Measurable (R m))
    (total restricted : ℝ≥0∞) :
    let p := 2*Real.pi
    let k (b : ℝ × ℝ) := linkedPhase ![b.1,b.2] 0 0
    let P (b : ℝ × ℝ) (m : ℤ) :=
      physicalChannelShell A hA a ha hell hAs (k b) (E-L) (E+L) m
    let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
    let J (m : ℤ) := {b : ℝ × ℝ | |b.1+p*(m:ℝ)+p*(n:ℝ)/2| ≤
      D*Real.sqrt (E+L+1)/|(n:ℝ)|}
    let K := ENNReal.ofReal (((2*L*Hmax+2*Fmax*Dmax/Real.sqrt a)/(2*p*D))^2)
    let B := ENNReal.ofReal (‖smoothL2Mul e he‖^2)
    let f (b : ℝ × ℝ) := K*(∑' m : ℤ, R m b)+B*(∑' m : ℤ, (J m).indicator (R m) b)
    (∀ (m : ℤ) (b : ℝ × ℝ), b ∈ Ioc 0 p ×ˢ Ioc 0 p →
      (Module.finrank ℂ (P b m) : ℝ≥0∞) ≤ R m b) →
    (∫⁻ b, ∑' m : ℤ, R m b ∂μ) ≤ total →
    (∫⁻ b, ∑' m : ℤ, (J m).indicator (R m) b ∂μ) ≤ restricted →
    Measurable f ∧
      (∀ b ∈ Ioc 0 p ×ˢ Ioc 0 p,
        (∑' m : ℤ, ENNReal.ofReal (shellHilbertSchmidtSq (P b m) (P b (m+n)) M)) ≤ f b) ∧
      (∫⁻ b, f b ∂μ) ≤ K*total+B*restricted := by
  intro p k P M μ J K B f hRank hTotal hRestricted
  let Source (b : ℝ × ℝ) := ∑' m : ℤ, R m b
  let Restricted (b : ℝ × ℝ) := ∑' m : ℤ, (J m).indicator (R m) b
  have hJ (m : ℤ) : MeasurableSet (J m) :=
    (isClosed_le (by fun_prop : Continuous (fun b : ℝ × ℝ =>
      |b.1+p*(m:ℝ)+p*(n:ℝ)/2|)) continuous_const).measurableSet
  have hS : Measurable Source := Measurable.tsum hR
  have hT : Measurable Restricted := Measurable.tsum (fun m => (hR m).indicator (hJ m))
  have hKS : Measurable (fun b => K*Source b) := measurable_const.mul hS
  refine ⟨hKS.add (measurable_const.mul hT),?_,?_⟩
  · intro b hb
    change _ ≤ K*(∑' m : ℤ, R m b)+B*(∑' m : ℤ, (J m).indicator (R m) b)
    rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro m
    by_cases hbJ : b ∈ J m
    · rw [indicator_of_mem hbJ]
      have hBound := (physicalChannelShell_hilbertSchmidt_bounds A hA a ha hell hAs hdiag
        h e hs he hfrac hstationary (k := k b) (l := k b) (fun _ _ => rfl)
        m n E hL hEL zero_lt_one hH hDeriv hF).1
      exact (ofReal_le_mul_of_rank hBound (hRank m b hb)).trans le_add_self
    · rw [indicator_of_notMem hbJ,mul_zero,add_zero]
      have hPhase : k b 1 = b.1 := by
        change b.1-(0:ℝ)*0 = b.1
        ring
      have hOutside : D*Real.sqrt (E+L+1)/|(n:ℝ)| ≤
          |2*Real.pi*(m:ℝ)+k b 1+(2*Real.pi*(n:ℝ))/2| := by
        have hlt : D*Real.sqrt (E+L+1)/|(n:ℝ)| < |b.1+p*(m:ℝ)+p*(n:ℝ)/2| :=
          lt_of_not_ge hbJ
        change D*Real.sqrt (E+L+1)/|(n:ℝ)| ≤ |p*(m:ℝ)+k b 1+p*(n:ℝ)/2|
        rw [hPhase,add_comm (p*(m:ℝ)) b.1]
        exact hlt.le
      have hBound := physicalChannelShell_hilbertSchmidtSq_le_of_outsideChannel A hA a ha hell
        hAs hdiag h e hs he hfrac hstationary (k b) m n hn E hL hEL hD hH hDeriv hF hOutside
      exact ofReal_le_mul_of_rank hBound (hRank m b hb)
  · change (∫⁻ b, K*Source b+B*Restricted b ∂μ) ≤ K*total+B*restricted
    rw [lintegral_add_left hKS,lintegral_const_mul _ hS,lintegral_const_mul _ hT]
    gcongr

/-- The total expected rank bounds the averaged squared Hilbert–Schmidt
sum at every Fourier shift. -/
theorem lintegral_physicalShellBlockSq_le_totalRank
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i)
    (e : Cell → ℂ) (he : SmoothPeriodicScalar e) (n : ℤ) (E L : ℝ)
    (R : ℤ → ℝ × ℝ → ℝ≥0∞) (hR : ∀ m, Measurable (R m)) (total : ℝ≥0∞) :
    let p := 2*Real.pi
    let k (b : ℝ × ℝ) := linkedPhase ![b.1,b.2] 0 0
    let P (b : ℝ × ℝ) (m : ℤ) :=
      physicalChannelShell A hA a ha hell hAs (k b) (E-L) (E+L) m
    let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
    (∀ (m : ℤ) (b : ℝ × ℝ), b ∈ Ioc 0 p ×ˢ Ioc 0 p →
      (Module.finrank ℂ (P b m) : ℝ≥0∞) ≤ R m b) →
    (∫⁻ b, ∑' m : ℤ, R m b ∂μ) ≤ total →
    (∫⁻ b, ∑' m : ℤ, ENNReal.ofReal (shellHilbertSchmidtSq (P b m) (P b (m+n)) M) ∂μ) ≤
      ENNReal.ofReal (‖smoothL2Mul e he‖^2)*total := by
  intro p k P M μ hRank hTotal
  obtain ⟨_,hDom,hBound⟩ := physicalShellBlockMajorant_of_totalRank
    A hA a ha hell hAs e he n E L R hR total hRank hTotal
  exact (lintegral_mono_ae ((ae_mem_rawPhaseBox p).mono hDom)).trans hBound

/-- The total and restricted rank averages bound the physical block
average, with the inverse-square exterior factor for a nonzero shift. -/
theorem lintegral_physicalShellBlockSq_le_of_rankEnvelope
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (hAs : ∀ x i j, A x i j = A x j i) (hdiag : ∀ x i j, i ≠ j → A x i j = 0)
    (h e : Cell → ℂ) (hs : SmoothPeriodicScalar h) (he : SmoothPeriodicScalar e)
    (hfrac : ∀ x, (A x 1 1 : ℂ)*h x = e x)
    (hstationary : ∀ (i : Fin 3), i ≠ 2 → ∀ x t, h (x+coordinateShift i t) = h x)
    (n : ℤ) (hn : n ≠ 0) (E : ℝ) {L D : ℝ}
    (hL : 0 ≤ L) (hEL : 0 ≤ E+L) (hD : 0 < D)
    {Hmax Dmax Fmax : ℝ} (hH : ∀ x, ‖h x‖ ≤ Hmax)
    (hDeriv : ∀ x, ‖scalarMomentum 2 h x‖ ≤ Dmax)
    (hF : ‖fieldEntryCLM A hA 2 2‖ ≤ Fmax)
    (R : ℤ → ℝ × ℝ → ℝ≥0∞) (hR : ∀ m, Measurable (R m))
    (total restricted : ℝ≥0∞) :
    let p := 2*Real.pi
    let k (b : ℝ × ℝ) := linkedPhase ![b.1,b.2] 0 0
    let P (b : ℝ × ℝ) (m : ℤ) :=
      physicalChannelShell A hA a ha hell hAs (k b) (E-L) (E+L) m
    let M := (smoothL2Mul e he).comp (characterL2Mul (firstChannelCharacter n))
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p))
    let J (m : ℤ) := {b : ℝ × ℝ | |b.1+p*(m:ℝ)+p*(n:ℝ)/2| ≤
      D*Real.sqrt (E+L+1)/|(n:ℝ)|}
    (∀ (m : ℤ) (b : ℝ × ℝ), b ∈ Ioc 0 p ×ˢ Ioc 0 p →
      (Module.finrank ℂ (P b m) : ℝ≥0∞) ≤ R m b) →
    (∫⁻ b, ∑' m : ℤ, R m b ∂μ) ≤ total →
    (∫⁻ b, ∑' m : ℤ, (J m).indicator (R m) b ∂μ) ≤ restricted →
    (∫⁻ b, ∑' m : ℤ, ENNReal.ofReal (shellHilbertSchmidtSq (P b m) (P b (m+n)) M) ∂μ) ≤
      ENNReal.ofReal (((2*L*Hmax+2*Fmax*Dmax/Real.sqrt a)/(2*p*D))^2)*total +
      ENNReal.ofReal (‖smoothL2Mul e he‖^2)*restricted := by
  intro p k P M μ J hRank hTotal hRestricted
  obtain ⟨_,hDom,hBound⟩ := physicalShellBlockMajorant_of_rankEnvelope A hA a ha hell
    hAs hdiag h e hs he hfrac hstationary n hn E hL hEL hD hH hDeriv hF
    R hR total restricted hRank hTotal hRestricted
  exact (lintegral_mono_ae ((ae_mem_rawPhaseBox p).mono hDom)).trans hBound

end PeriodicAcoustic.Class44
