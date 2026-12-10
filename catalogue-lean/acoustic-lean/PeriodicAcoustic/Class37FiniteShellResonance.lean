import PeriodicAcoustic.Class37TransverseShells
import PeriodicAcoustic.Class37ConstantTransverseGap

/-! The free shell contains finitely many Fourier labels. At high energy
the phases for which any of a prescribed finite collection of shifts
joins two labels in the shell have arbitrarily small measure. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PeriodicAcoustic.Class37

open Class43

/-- Quadratic free energy at transverse momentum shifted by the lattice. -/
def freeTransverseEnergy (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ)
    (b : TransversePhase) (m : TransverseIndex) : ℝ :=
  transverseQuadratic M (b+transverseLatticeShift p m)

/-- The set of real-space Fourier labels to retain in a free shell. -/
def freeTransverseShell (M : Matrix (Fin 2) (Fin 2) ℝ) (p e L : ℝ)
    (b : TransversePhase) : Set TransverseIndex :=
  {m | |freeTransverseEnergy M p b m-e| ≤ L}

theorem freeTransverseShell_finite (M : Matrix (Fin 2) (Fin 2) ℝ)
    {a p : ℝ} (ha : 0 < a) (hp : 0 < p)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic M x)
    (e L : ℝ) (b : TransversePhase) : (freeTransverseShell M p e L b).Finite := by
  let R := Real.sqrt ((e+L)/a)
  obtain ⟨N,hN⟩ := exists_nat_ge ((R+max |b 0| |b 1|)/p)
  apply (Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ))).finite_toSet.subset
  intro m hm
  change m ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ))
  rw [Fintype.mem_piFinset]
  intro i
  have hm₁ : freeTransverseEnergy M p b m ≤ e+L := by
    change |freeTransverseEnergy M p b m-e| ≤ L at hm
    have hh := (abs_le.mp hm).2
    linarith only [hh]
  let x := b+transverseLatticeShift p m
  have hi : (x i)^2 ≤ (e+L)/a := by
    have hterm : (x i)^2 ≤ x 0^2+x 1^2 := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hterm ha.le).trans ((hell x).trans hm₁)
  have hX : |b i+p*(m i : ℝ)| ≤ R := Real.abs_le_sqrt hi
  have hb : |b i| ≤ max |b 0| |b 1| := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm₀ : p*|(m i : ℝ)| ≤ R+max |b 0| |b 1| := by
    have ht := abs_sub (b i+p*(m i : ℝ)) (b i)
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hp] at ht
    exact ht.trans (add_le_add hX hb)
  have habs : |(m i : ℝ)| ≤ (N : ℝ) := by
    have hprod : p*|(m i : ℝ)| ≤ p*(N : ℝ) :=
      hm₀.trans (by simpa only [mul_comm ((N : ℝ)) p] using (div_le_iff₀ hp).mp hN)
    exact le_of_mul_le_mul_left hprod hp
  rw [Finset.mem_Icc]
  have hbounds := abs_le.mp habs
  exact ⟨by exact_mod_cast hbounds.1,by exact_mod_cast hbounds.2⟩

/-- The exceptional phases for a finite collection of momentum shifts,
with each shift allowed its own offset of the phase square. -/
def finiteShellBadPhases {ι : Type*} (M : Matrix (Fin 2) (Fin 2) ℝ) (p e L : ℝ)
    (s w : ι → TransversePhase) : Set TransversePhase :=
  ⋃ i, transversePeriodizedSet p (s i) (transverseShellPair M e L (w i))

/-- Quantitative control of every nonzero displacement in a fixed finite
collection. This bound is uniform in the offsets of the phase square. -/
theorem eventually_volume_finiteShellBadPhases_lt {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM : 0 < M 0 0) (hdet : 0 < M.det) {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L)
    (w : ι → TransversePhase) (hw : ∀ i, 0 < transverseQuadratic M (w i))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e : ℝ in atTop, ∀ s : ι → TransversePhase,
      volume (finiteShellBadPhases M p e L s w) < ENNReal.ofReal ε := by
  classical
  let r (i : ι) := Real.sqrt (transverseQuadratic M (w i))
  let c (i : ι) := 4*L^2/(Real.sqrt M.det*r i)
  have hc (i : ι) : 0 ≤ c i := by unfold c r; positivity
  have hcut : ∀ᶠ e : ℝ in atTop, ∀ i, 2*(L+(r i/2+L/r i)^2) ≤ e :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  have hsqrt : Tendsto (fun e : ℝ => Real.sqrt (e/2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_div_const_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_id)
  have ht : Tendsto (fun e : ℝ => (∑ i : ι, c i)/Real.sqrt (e/2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  have hsmall : ∀ᶠ e : ℝ in atTop, (∑ i : ι, c i)/Real.sqrt (e/2) < ε :=
    ht.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ),hcut,hsmall] with e he hcut hsmall
  intro s
  let U (i : ι) := transversePeriodizedSet p (s i) (transverseShellPair M e L (w i))
  have hV (i : ι) : volume (U i) ≤ ENNReal.ofReal (c i/Real.sqrt (e/2)) := by
    refine (volume_periodized_transverseShellPair_le_high M hMsym hM hdet
      hp he hL (s i) (w i) (hw i) (hcut i)).trans_eq ?_
    congr 1
    unfold c r
    ring
  calc
    volume (finiteShellBadPhases M p e L s w) ≤ ∑ i : ι, volume (U i) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ i : ι, ENNReal.ofReal (c i/Real.sqrt (e/2)) := Finset.sum_le_sum (fun i _ => hV i)
    _ = ENNReal.ofReal ((∑ i : ι, c i)/Real.sqrt (e/2)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hc i) (Real.sqrt_nonneg _)),
        Finset.sum_div]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hsmall

/-- Avoiding the shifted shell intersections rules out coupling by each
listed shift between any two retained lattice labels. -/
theorem sub_notMem_of_notMem_latticeShellBadPhases
    (M : Matrix (Fin 2) (Fin 2) ℝ) (p e L : ℝ) (J : Finset TransverseIndex)
    {b : TransversePhase} (hb : b ∈ transversePhaseBox p)
    (hbad : b ∉ finiteShellBadPhases M p e L (fun _ : J => 0)
      (fun j : J => transverseLatticeShift p j.1))
    {m n : TransverseIndex} (hm : m ∈ freeTransverseShell M p e L b)
    (hn : n ∈ freeTransverseShell M p e L b) : n-m ∉ J := by
  intro hJ
  apply hbad
  apply mem_iUnion.mpr
  refine ⟨⟨n-m,hJ⟩,hb,mem_iUnion.mpr ⟨m,?_⟩⟩
  have hEq : b+(0+transverseLatticeShift p m)+transverseLatticeShift p (n-m) =
      b+transverseLatticeShift p n := by
    funext i
    simp only [Pi.add_apply,zero_add,transverseLatticeShift,Pi.sub_apply,Int.cast_sub]
    ring
  change |transverseQuadratic M (b+(0+transverseLatticeShift p m))-e| ≤ L ∧
    |transverseQuadratic M (b+(0+transverseLatticeShift p m)+transverseLatticeShift p (n-m))-e| ≤ L
  rw [hEq,zero_add]
  exact ⟨hm,hn⟩

end PeriodicAcoustic.Class37
