import PeriodicAcoustic.Class60Class49SignedBridge

/-! A single transverse lattice coset sees precisely the matching
retained line material. The positive omitted axial rows remain present. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

private theorem retainedPairing_ge_lineGap_on_coset (k : Fin 5) (b : TransverseLattice) (f : CellL2)
    (hf : ∀ n : Index, Class59.lineDet k b (Fin.tail n) ≠ 0 → mFourierCoeff f n = 0) :
    Class59.retainedGapForm (Class59.retainedPhysicalFourier f) ≤ Class59.retainedPhysicalPairing f := by
  let v := Class59.retainedPhysicalFourier f
  let P (m : TransverseLattice) := Class59.lineDet k b m = 0
  have hv (m : TransverseLattice) (hm : ¬ P m) : v m = 0 := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    change Class59.retainedPhysicalFourier f m i = 0
    unfold Class59.retainedPhysicalFourier
    rw [Class59.physicalAxialBlockFourier_apply]
    apply hf
    simpa only [Fin.tail_cons] using hm
  have hMask : Class59.transverseBlockRestriction P v = v := by
    apply lp.ext
    funext m
    by_cases hm : P m
    · exact Class59.transverseBlockRestriction_of_mem _ _ hm
    · rw [Class59.transverseBlockRestriction_of_not_mem _ _ hm, hv m hm]
  have hLine (m n : TransverseLattice) (hm : P m) (hn : P n) :
      Class59.lineDet k m n = 0 := by
    dsimp only [P] at hm hn
    unfold Class59.lineDet at hm hn ⊢
    linear_combination hn - hm
  have hComp := Class59.transverseMaterial_compression_eq_line P k hLine
    Class59.retainedConstantBlock Class59.retainedDirectionalBlock v
  rw [hMask] at hComp
  change Class59.transverseBlockRestriction P (Class59.retainedFourierOperator v) =
    Class59.transverseBlockRestriction P (Class59.retainedLineFourierOperator k v) at hComp
  have hPair (w : Class59.RetainedBlocks) :
      ⟪Class59.transverseBlockRestriction P w, v⟫_ℂ = ⟪w, v⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro m
    by_cases hm : P m
    · rw [Class59.transverseBlockRestriction_of_mem _ _ hm]
    · rw [hv m hm, inner_zero_right, inner_zero_right]
  have hEq := congrArg (fun w : Class59.RetainedBlocks => ⟪w, v⟫_ℂ) hComp
  rw [hPair, hPair] at hEq
  change Class59.retainedGapForm v ≤ (⟪Class59.retainedFourierOperator v, v⟫_ℂ).re
  rw [hEq]
  exact Class59.retainedLineFourierOperator_ge_gap k v

theorem class49_dividedSignedForm_ge_lineGap_and_tail (k : Fin 5) (b : TransverseLattice)
    (e : ℝ) (β : Class59.TransversePhase) (u : formGraph 0)
    (hu : ∀ n : Index, Class59.lineDet k b (Fin.tail n) ≠ 0 →
      mFourierCoeff (formGraphValue 0 u) n = 0) :
    Class59.retainedGapForm (Class59.retainedPhysicalFourier (formGraphValue 0 u)) +
      Class59.axialExteriorTail 4 (formGraphValue 0 u) ≤ Class59.dividedSignedForm e β u := by
  have hFull := Class59.add_axialExteriorTail_le_dividedSignedForm_of_finite e β 4
    (fun v => Class59.retainedPhysicalPairing (formGraphValue 0 v))
    (Class59.retainedPhysicalPairing_continuous.comp (formGraphValue 0).continuous)
    (Class59.finiteSignedLower_of_finiteReflectedAxialRows e β 4 _
      (Class59.finiteReflectedSignedLower e β)) u
  exact (add_le_add (retainedPairing_ge_lineGap_on_coset k b (formGraphValue 0 u) hu) le_rfl).trans hFull

theorem class49_stationarySignedFiniteForm_line_lower (k : Fin 5)
    (hMass : ∀ u : formGraph 0, (1/25 : ℝ) * ‖formGraphValue 0 u‖ ^ 2 ≤
      Class59.retainedGapForm (Class59.retainedPhysicalFourier (formGraphValue 0 u)) +
        Class59.axialExteriorTail 4 (formGraphValue 0 u))
    (F : Finset Index) (f : Index → ℂ) :
    (1/25 : ℝ) * (∑ n ∈ F, ‖f n‖ ^ 2) ≤
      stationarySignedFiniteForm (stationaryLineAverage Class49.tensor (Class59.resonantShift k))
        (1 / 2) Class59.theta F f := by
  classical
  let q := Class59.resonantShift k
  let A := stationaryLineAverage Class49.tensor q
  let label (n : Index) := transverseDet q (Fin.tail n)
  let Y := F.image label
  let G (b : ℤ) := F.filter (fun n => label n = b)
  let Q (n m : Index) := (conj (f n) * stationarySignedFourierEntry A (1 / 2) Class59.theta n m * f m).re
  have hMaps (n : Index) (hn : n ∈ F) : label n ∈ Y := Finset.mem_image_of_mem _ hn
  have hdet (m n : Index) :
      transverseDet q (Fin.tail (n - m)) = label n - label m := by
    change transverseDet q (Fin.tail n - Fin.tail m) = _
    unfold label transverseDet
    simp only [Pi.sub_apply]
    ring
  have hMassSplit : (1/25 : ℝ) * (∑ n ∈ F, ‖f n‖ ^ 2) =
      ∑ b ∈ Y, (1/25 : ℝ) * ∑ n ∈ G b, ‖f n‖ ^ 2 := by
    rw [← Finset.mul_sum]
    exact congrArg ((1/25 : ℝ) * ·) (Finset.sum_fiberwise_of_maps_to hMaps (fun n => ‖f n‖ ^ 2)).symm
  have hRows (b : ℤ) (n : Index) (hn : n ∈ G b) :
      ∑ m ∈ G b, Q n m = ∑ m ∈ F, Q n m := by
    have hnb : n ∈ F ∧ label n = b := Finset.mem_filter.mp hn
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro m hm hmb
    have hnm : transverseDet q (Fin.tail (n - m)) ≠ 0 := by
      rw [hdet]
      intro h
      exact hmb (Finset.mem_filter.mpr ⟨hm, (sub_eq_zero.mp h).symm.trans hnb.2⟩)
    simp only [Q, A, stationarySignedFourierEntry, stationaryLineAverage_coefficient,
      ite_eq_right hnm, mul_zero, zero_mul, Complex.zero_re]
  have hForm : stationarySignedFiniteForm A (1 / 2) Class59.theta F f =
      ∑ b ∈ Y, stationarySignedFiniteForm A (1 / 2) Class59.theta (G b) f := by
    symm
    change (∑ b ∈ Y, ∑ n ∈ G b, ∑ m ∈ G b, Q n m) = ∑ n ∈ F, ∑ m ∈ F, Q n m
    calc
      _ = ∑ b ∈ Y, ∑ n ∈ G b, ∑ m ∈ F, Q n m :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n hn => hRows b n hn
      _ = _ := Finset.sum_fiberwise_of_maps_to hMaps (fun n => ∑ m ∈ F, Q n m)
  change _ ≤ stationarySignedFiniteForm A (1 / 2) Class59.theta F f
  rw [hMassSplit, hForm]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
  let u := literalFourierGraph (G (label r)) f
  let c := mFourierCoeff (formGraphValue 0 u)
  have hlabel (n : Index) (hn : n ∈ G (label r)) : label n = label r := (Finset.mem_filter.mp hn).2
  have hu (n : Index) (hn : Class59.lineDet k (Fin.tail r) (Fin.tail n) ≠ 0) :
      c n = 0 := by
    have hn' : n ∉ G (label r) := by
      intro h
      apply hn
      change transverseDet q (Fin.tail (n - r)) = 0
      rw [hdet, hlabel n h, sub_self]
    simp only [c, u, literalFourierGraph_coeff, ite_eq_right hn']
  have hMassU : (∑ n ∈ G (label r), ‖f n‖ ^ 2) = ‖formGraphValue 0 u‖ ^ 2 := by
    rw [← fourierSquareMass_coeff]
    unfold fourierSquareMass
    change _ = ∑' n : Index, ‖c n‖ ^ 2
    rw [tsum_eq_sum (s := G (label r)) (fun n hn => by simp [c, u, literalFourierGraph_coeff, hn])]
    exact Finset.sum_congr rfl fun n hn => by simp only [c, u, literalFourierGraph_coeff, ite_eq_left hn]
  have hQ : stationarySignedFiniteForm A (1 / 2) Class59.theta (G (label r)) f =
      stationarySignedFiniteForm Class49.tensor (1 / 2) Class59.theta (G (label r)) f := by
    apply stationarySignedFiniteForm_congr_entries
    intro n hn m hm
    have hnm : transverseDet q (Fin.tail (n - m)) = 0 := by rw [hdet, hlabel n hn, hlabel m hm, sub_self]
    simp only [stationarySignedFourierEntry, A, stationaryLineAverage_coefficient, ite_eq_left hnm]
  rw [hMassU, hQ, stationarySignedFiniteForm_eq_class49_dividedSignedForm 0 0]
  exact (hMass u).trans (class49_dividedSignedForm_ge_lineGap_and_tail k (Fin.tail r) 0 0 u hu)

end PeriodicAcoustic.Class60
