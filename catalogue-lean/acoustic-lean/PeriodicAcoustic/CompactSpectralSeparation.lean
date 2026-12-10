import PeriodicAcoustic.GenericAnchor
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Fintype.Pi

/-! Sharp uniform separation on compact energy windows, including
constant Fourier operators which are coercive only on a lattice quotient. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace PeriodicAcoustic

def eitherSpectralGap (S T : Set ℝ) (E δ : ℝ) : Prop :=
  (∀ x∈S, δ ≤ |x-E|) ∨ (∀ y∈T, δ ≤ |y-E|)

theorem eitherSpectralGap_iff_infDist {S T : Set ℝ} (hS : S.Nonempty) (hT : T.Nonempty)
    (E δ : ℝ) : eitherSpectralGap S T E δ ↔ δ ≤ max (infDist E S) (infDist E T) := by
  rw [le_max_iff]
  have h (U : Set ℝ) (hu : U.Nonempty) : (∀ x∈U, δ ≤ |x-E|) ↔ δ ≤ infDist E U := by
    rw [Metric.le_infDist hu]
    constructor
    · intro hh x hx; simpa only [Real.dist_eq,abs_sub_comm] using hh x hx
    · intro hh x hx; simpa only [Real.dist_eq,abs_sub_comm] using hh hx
  exact or_congr (h S hS) (h T hT)

/-- On a nonempty compact energy window, the best possible common
either-set gap is positive and attained at an energy in the window. -/
theorem compact_eitherSpectralGap_optimal {S T W : Set ℝ} (hS : IsClosed S) (hT : IsClosed T)
    (hnS : S.Nonempty) (hnT : T.Nonempty) (hd : Disjoint S T) (hc : IsCompact W) (hn : W.Nonempty) :
    ∃ E ∈ W, ∃ δ>0, δ = max (infDist E S) (infDist E T) ∧
      (∀ y ∈ W, eitherSpectralGap S T y δ) ∧ (∀ d, (∀ y ∈ W,eitherSpectralGap S T y d) → d ≤ δ) := by
  let g := fun y : ℝ => max (infDist y S) (infDist y T)
  have hcont : Continuous g := (continuous_infDist_pt S).max (continuous_infDist_pt T)
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
  have hpos : 0 < g x := by
    by_cases hs : x ∈ S
    · have ht : x ∉ T := fun ht => Set.disjoint_left.mp hd hs ht
      exact ((hT.notMem_iff_infDist_pos hnT).mp ht).trans_le (le_max_right _ _)
    · exact ((hS.notMem_iff_infDist_pos hnS).mp hs).trans_le (le_max_left _ _)
  exact ⟨x,hx,g x,hpos,rfl,fun y hy => (eitherSpectralGap_iff_infDist hnS hnT _ _).mpr (hmin hy),
    fun d hb => (eitherSpectralGap_iff_infDist hnS hnT _ _).mp (hb x hx)⟩

theorem compact_eitherSpectralGap {S T W : Set ℝ} (hS : IsClosed S) (hT : IsClosed T)
    (hnS : S.Nonempty) (hnT : T.Nonempty) (hd : Disjoint S T) (hc : IsCompact W) :
    ∃ δ>0, ∀ y ∈ W, eitherSpectralGap S T y δ := by
  rcases W.eq_empty_or_nonempty with rfl | hn
  · exact ⟨1,zero_lt_one,fun _ h => False.elim h⟩
  · obtain ⟨_,_,δ,hδ,_,h,_⟩ := compact_eitherSpectralGap_optimal hS hT hnS hnT hd hc hn
    exact ⟨δ,hδ,h⟩

theorem spectralValues_closed_of_finite_below {S : Set ℝ} (hfin : ∀ R : ℝ,(S ∩ Iic R).Finite) :
    IsClosed S := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ht : x ∈ (S ∩ Iic (x+1))ᶜ := fun h => hx h.1
  filter_upwards [(hfin (x+1)).isClosed.isOpen_compl.mem_nhds ht,
    gt_mem_nhds (show x<x+1 by linarith)] with y hy hy'
  exact fun hs => hy ⟨hs,hy'.le⟩

/-- Fourier indices need only have finitely many *distinct* quotient
indices below a given energy; the fibres of the marking can be infinite. -/
theorem finite_below_of_coercive_marking {α ι : Type*} [Fintype ι]
    (mark : α → ι → ℤ) (q : ι → ℝ) (H : (ι → ℝ) → ℝ) (a : ℝ) (ha : 0<a)
    (hH : ∀ v, a * ∑ i,v i^2 ≤ H v) (R : ℝ) :
    (Set.range (fun n => H (fun i => 2*Real.pi*(mark n i:ℝ)+q i)) ∩ Iic R).Finite := by
  classical
  let u (m : ι→ℤ) := fun i => 2*Real.pi*(m i:ℝ)+q i
  let M := Real.sqrt (R/a)
  let box : Finset (ι→ℤ) := Fintype.piFinset fun i =>
    Finset.Icc (⌈(-M-q i)/(2*Real.pi)⌉:ℤ) ⌊(M-q i)/(2*Real.pi)⌋
  refine (box.finite_toSet.image (fun m => H (u m))).subset ?_
  rintro _ ⟨⟨n,rfl⟩,hR⟩
  refine ⟨mark n,Fintype.mem_piFinset.mpr (fun i => ?_),rfl⟩
  have hsum : ∑ j, (u (mark n) j)^2 ≤ R/a := (le_div_iff₀ ha).mpr (by
    rw [mul_comm]; exact (hH (u (mark n))).trans hR)
  have hi := (Finset.single_le_sum (s:=Finset.univ) (fun j _ => sq_nonneg (u (mark n) j)) (Finset.mem_univ i)).trans hsum
  have hab := abs_le.mp (Real.abs_le_sqrt hi)
  have hπ : 0<2*Real.pi := by positivity
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.ceil_le.mpr; apply (div_le_iff₀ hπ).mpr
    dsimp only [u] at hab
    dsimp only [M]; linarith [hab.1]
  · apply Int.le_floor.mpr; apply (le_div_iff₀ hπ).mpr
    dsimp only [u] at hab
    dsimp only [M]; linarith [hab.2]

/-- Any finite-rank integer lattice marking of the momentum gives closed
quadratic values as soon as the form on the marked coordinates is coercive. -/
theorem closed_values_of_coercive_marking {α ι : Type*} [Fintype ι]
    (mark : α → ι → ℤ) (q : ι → ℝ) (H : (ι → ℝ) → ℝ) (a : ℝ) (ha : 0<a)
    (hH : ∀ v, a * ∑ i,v i^2 ≤ H v) :
    IsClosed (Set.range (fun n => H (fun i => 2*Real.pi*(mark n i:ℝ)+q i))) :=
  spectralValues_closed_of_finite_below (finite_below_of_coercive_marking mark q H a ha hH)

/-- The closure hypothesis and the quadratic phase separation can be
verified independently. One choice of phase works for every compact window. -/
theorem constantMatrix_compact_gaps_of_closed (B : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j,B i j = B j i) (hb : 0 < B 0 0) (k₀ q : Phase)
    (V : Set ℝ) (hV : IsOpen V) (hnV : V.Nonempty)
    (hc : ∀ k, IsClosed (range (constantModeEnergy B k))) :
    ∃ t∈V, ∀ W : Set ℝ, IsCompact W → ∃ δ>0, ∀ E∈W,
      eitherSpectralGap (range (constantModeEnergy B k₀))
        (range (constantModeEnergy B (Function.update q 0 t))) E δ := by
  obtain ⟨t,ht,hsep⟩ := constantTensor_exists_separated B hs hb k₀ q V hV hnV
  refine ⟨t,ht,fun W hW => compact_eitherSpectralGap (hc _) (hc _) (range_nonempty _) (range_nonempty _) ?_ hW⟩
  apply Set.disjoint_left.mpr
  rintro E ⟨m,hm⟩ ⟨n,hn⟩
  exact hsep E ⟨(constantTensor_present_iff B hs k₀ E).mpr ⟨m,hm⟩,
    (constantTensor_present_iff B hs _ E).mpr ⟨n,hn⟩⟩

/-- If the stiffness factors through an integer matrix and an elliptic
quadratic form on the image coordinates, bounded windows contain only
finitely many distinct values even if individual eigenspaces are infinite. -/
theorem constantModeEnergy_finite_below_of_integer_factor {ι : Type*} [Fintype ι]
    (B : Fin 3 → Fin 3 → ℝ) (L : ι → Fin 3 → ℤ) (H : (ι→ℝ)→ℝ)
    (hfac : ∀ v : Phase, (∑ i,∑ j,B i j*(v i*v j)) = H (fun i => ∑ j,(L i j:ℝ)*v j))
    (a : ℝ) (ha : 0<a) (hH : ∀ v, a * ∑ i,v i^2 ≤ H v) (k : Phase) (R : ℝ) :
    (range (constantModeEnergy B k) ∩ Iic R).Finite := by
  let mark (n : Index) (i : ι) : ℤ := ∑ j,L i j*n j
  let q (i : ι) : ℝ := ∑ j,(L i j:ℝ)*k j
  have he : constantModeEnergy B k = fun n => H (fun i => 2*Real.pi*(mark n i:ℝ)+q i) := by
    funext n
    rw [constantModeEnergy,hfac]
    congr 1; funext i
    simp only [momentum,mark,q,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [he]
  exact finite_below_of_coercive_marking mark q H a ha hH R

theorem constantMatrix_compact_gaps_of_integer_factor {ι : Type*} [Fintype ι]
    (B : Fin 3 → Fin 3 → ℝ) (hs : ∀ i j,B i j = B j i) (hb : 0<B 0 0)
    (L : ι → Fin 3 → ℤ) (H : (ι→ℝ)→ℝ)
    (hfac : ∀ v : Phase, (∑ i,∑ j,B i j*(v i*v j)) = H (fun i => ∑ j,(L i j:ℝ)*v j))
    (a : ℝ) (ha : 0<a) (hH : ∀ v, a * ∑ i,v i^2 ≤ H v)
    (k₀ q : Phase) (V : Set ℝ) (hV : IsOpen V) (hn : V.Nonempty) :
    ∃ t∈V, ∀ W : Set ℝ, IsCompact W → ∃ δ>0, ∀ E∈W,
      eitherSpectralGap (range (constantModeEnergy B k₀))
        (range (constantModeEnergy B (Function.update q 0 t))) E δ :=
  constantMatrix_compact_gaps_of_closed B hs hb k₀ q V hV hn fun k =>
    spectralValues_closed_of_finite_below (constantModeEnergy_finite_below_of_integer_factor B L H hfac a ha hH k)

/-- Along any direction on which the constant quadratic form is nonzero,
only countably many phases collide with a prescribed comparison spectrum. -/
theorem constantValues_collision_parameters_countable (B : Fin 3→Fin 3→ℝ)
    (k₀ q d : Phase) (hd : ∑ i,∑ j,B i j*(d i*d j) ≠ 0) :
    {t : ℝ | ¬ Disjoint (range (constantModeEnergy B k₀))
      (range (constantModeEnergy B (q+t•d)))}.Countable := by
  classical
  let a := ∑ i,∑ j,B i j*(d i*d j)
  let b (n : Index) := ∑ i,∑ j,B i j*(d i*momentum q n j + momentum q n i*d j)
  let p (n m : Index) : Polynomial ℝ := Polynomial.C a * Polynomial.X^2 +
    Polynomial.C (b n) * Polynomial.X + Polynomial.C (constantModeEnergy B q n - constantModeEnergy B k₀ m)
  have hnon (n m : Index) : p n m ≠ 0 := by
    intro he
    have hc : (p n m).coeff 2 = a := by simp [p,Polynomial.coeff_add]
    rw [he,Polynomial.coeff_zero] at hc; exact hd hc.symm
  have hev (n m : Index) (t : ℝ) : (p n m).eval t =
      constantModeEnergy B (q+t•d) n - constantModeEnergy B k₀ m := by
    simp [p,a,b,constantModeEnergy,momentum,Fin.sum_univ_three]; ring
  apply (countable_iUnion (fun n => countable_iUnion (fun m =>
    (Polynomial.finite_setOfPred_isRoot (hnon n m)).countable))).mono
  intro t ht
  obtain ⟨y,hy₀,hy₁⟩ := Set.not_disjoint_iff.mp ht
  obtain ⟨n,hn⟩ := hy₁
  obtain ⟨m,hm⟩ := hy₀
  exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨m,show (p n m).eval t=0 by rw [hev,hn,hm,sub_self]⟩⟩

/-- A nonzero integer marking, of any rank and orientation, suffices to
choose the comparison phase in any specified open region of phase space. -/
theorem nonzero_integerFactor_compact_gaps {ι : Type*} [Fintype ι]
    (B : Fin 3 → Fin 3 → ℝ) (L : ι → Fin 3 → ℤ) (hL : ∃ i j,L i j ≠ 0) (H : (ι→ℝ)→ℝ)
    (hfac : ∀ v : Phase, (∑ i,∑ j,B i j*(v i*v j)) = H (fun i => ∑ j,(L i j:ℝ)*v j))
    (a : ℝ) (ha : 0<a) (hH : ∀ v, a * ∑ i,v i^2 ≤ H v)
    (k₀ : Phase) (U : Set Phase) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ k∈U, ∀ W : Set ℝ, IsCompact W → ∃ δ>0, ∀ E∈W,
      eitherSpectralGap (range (constantModeEnergy B k₀)) (range (constantModeEnergy B k)) E δ := by
  classical
  obtain ⟨l,j,hl⟩ := hL
  let d : Phase := Pi.single j 1
  have hsum (i : ι) : ∑ j', (L i j':ℝ)*d j' = (L i j:ℝ) := by simp [d,Pi.single_apply]
  have hd : ∑ i,∑ j', B i j'*(d i*d j') ≠ 0 := by
    rw [hfac]
    simp_rw [hsum]
    have hpos : 0 < ∑ i,(L i j:ℝ)^2 := (sq_pos_of_ne_zero (by exact_mod_cast hl : (L l j:ℝ)≠0)).trans_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (L i j:ℝ)) (Finset.mem_univ l))
    exact ((mul_pos ha hpos).trans_le (hH _)).ne'
  obtain ⟨q,hq⟩ := hn
  let f (t : ℝ) := q+t•d
  have hf : Continuous f := by dsimp [f]; fun_prop
  have h₀ : 0 ∈ f ⁻¹' U := by simpa [f] using hq
  obtain ⟨t,ht,hsep⟩ := dense_iff_inter_open.mp ((constantValues_collision_parameters_countable B k₀ q d hd).dense_compl ℝ)
    (f ⁻¹' U) (hU.preimage hf) ⟨0,h₀⟩
  have hc (k : Phase) : IsClosed (range (constantModeEnergy B k)) := spectralValues_closed_of_finite_below
    (constantModeEnergy_finite_below_of_integer_factor B L H hfac a ha hH k)
  exact ⟨f t,ht,fun W hW => compact_eitherSpectralGap (hc k₀) (hc (f t)) (range_nonempty _) (range_nonempty _)
    (not_not.mp hsep) hW⟩

end PeriodicAcoustic
