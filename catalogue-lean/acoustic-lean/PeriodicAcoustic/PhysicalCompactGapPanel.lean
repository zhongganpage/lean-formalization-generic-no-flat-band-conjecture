import PeriodicAcoustic.PhysicalFibreSpectralGap

/-! On a compact energy set, absence of flat energies is equivalent to a
uniform spectral gap for a finite panel of real phases. -/

noncomputable section

open Set

namespace PeriodicAcoustic

/-- A continuous collection of positive witnesses at every point of a
compact set admits a finite panel with a common positive lower bound. -/
theorem exists_finite_positive_panel_on_compact {X ι : Type*} [TopologicalSpace X]
    {I : Set X} (hI : IsCompact I) (F : ι → X → ℝ) (hF : ∀ j, Continuous (F j))
    (hpos : ∀ x ∈ I, ∃ j, 0 < F j x) :
    ∃ P : Finset ι, ∃ g > 0, ∀ x ∈ I, ∃ j ∈ P, g ≤ F j x := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀,hx₀⟩
  · exact ⟨∅,1,zero_lt_one,fun _ h => False.elim h⟩
  let J := ι × {g : ℝ // 0 < g}
  let U (j : J) : Set X := {x | (j.2 : ℝ) < F j.1 x}
  have hopen (j : J) : IsOpen (U j) := isOpen_lt continuous_const (hF j.1)
  have hcover : I ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j,hj⟩ := hpos x hx
    exact mem_iUnion.mpr ⟨⟨j,⟨F j x / 2,half_pos hj⟩⟩,half_lt_self hj⟩
  obtain ⟨Q,hQ⟩ := hI.elim_finite_subcover U hopen hcover
  have hfinite x (hx : x ∈ I) := mem_iUnion₂.mp (hQ hx)
  obtain ⟨j₀,hj₀,_⟩ := hfinite x₀ hx₀
  obtain ⟨jmin,_,hmin⟩ := Q.exists_min_image (fun j : J => (j.2 : ℝ)) ⟨j₀,hj₀⟩
  refine ⟨Q.image Prod.fst,jmin.2,jmin.2.property,fun x hx => ?_⟩
  obtain ⟨j,hj,hxU⟩ := hfinite x hx
  exact ⟨j.1,Finset.mem_image_of_mem Prod.fst hj,(hmin j hj).trans (le_of_lt hxU)⟩

/-- At each energy in a compact window, the finite panel contains some
phase whose actual physical real spectrum stays a common positive distance away. -/
theorem noFlatOn_iff_finite_spectral_gap_panel_on_compact (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) {I : Set ℝ} (hI : IsCompact I) :
    NoFlatOn A I ↔ ∃ P : Finset Phase, ∃ g > 0,
      ∀ E ∈ I, ∃ k ∈ P,
        g ≤ Metric.infDist E (realOperatorSpectrum (realFibreOperator A hA a ha hell k)) := by
  let S (k : Phase) := realOperatorSpectrum (realFibreOperator A hA a ha hell k)
  have hpos (k : Phase) (E : ℝ) : 0 < Metric.infDist E (S k) ↔ ¬ Present A k E := by
    have he := realFibreOperator_realSpectrum_eq_present A hA hsym a ha hell k
    have hs : IsClosed (S k) := by
      change IsClosed (realOperatorSpectrum (realFibreOperator A hA a ha hell k))
      rw [he]
      exact isClosed_realFibrePresent A hA a ha hell k
    have hn : (S k).Nonempty := realFibreOperator_realSpectrum_nonempty A hA hsym a ha hell k
    rw [← hs.notMem_iff_infDist_pos hn]
    change (E ∉ realOperatorSpectrum (realFibreOperator A hA a ha hell k)) ↔ _
    rw [he]
    rfl
  constructor
  · intro hn
    refine exists_finite_positive_panel_on_compact hI
      (fun k E => Metric.infDist E (S k)) (fun k => Metric.continuous_infDist_pt _) ?_
    intro E hE
    obtain ⟨k,hk⟩ := hn E hE
    exact ⟨k,(hpos k E).mpr hk⟩
  · rintro ⟨P,g,hg,hP⟩ E hE
    obtain ⟨k,_,hk⟩ := hP E hE
    exact ⟨k,(hpos k E).mp (hg.trans_le hk)⟩

end PeriodicAcoustic
