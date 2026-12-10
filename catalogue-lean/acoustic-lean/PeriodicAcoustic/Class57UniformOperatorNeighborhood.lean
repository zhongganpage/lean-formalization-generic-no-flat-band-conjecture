import PeriodicAcoustic.Class49RelativeNeighborhood

/-! Class 57 with the literal uniform Euclidean operator norm and its
topology. The reference interval is a hypothesis. -/

noncomputable section

open Set UnitAddTorus
open scoped ENNReal Matrix.Norms.L2Operator

namespace PeriodicAcoustic

private def pointwiseCoefficientOperator (A : Field) (x : Cell) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of (A x))

private theorem coefficientDifferenceOpNorm_eq_norm_sub (A B : Field) (x : Cell) :
    coefficientDifferenceOpNorm A B x =
      ‖pointwiseCoefficientOperator B x - pointwiseCoefficientOperator A x‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  let A' := Matrix.of (A x)
  let B' := Matrix.of (B x)
  let D := B' - A'
  change @norm (Matrix (Fin 3) (Fin 3) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm D =
    ‖T B' - T A'‖
  calc
    _ = ‖T D‖ := Matrix.cstar_norm_def D
    _ = _ := congrArg norm (map_sub T B' A')

private theorem coefficientDifferenceOpNorm_nonneg (A B : Field) (x : Cell) :
    0 ≤ coefficientDifferenceOpNorm A B x := by
  rw [coefficientDifferenceOpNorm_eq_norm_sub]
  exact norm_nonneg _

/-- The pointwise uniform Euclidean operator norm of the coefficient difference,
with infinity permitted for fields without a finite uniform bound. -/
def coefficientUniformEDist (A B : Field) : ℝ≥0∞ :=
  ⨆ x : Cell, ENNReal.ofReal (coefficientDifferenceOpNorm A B x)

private theorem ofReal_pointwise_le_uniformEDist (A B : Field) (x : Cell) :
    ENNReal.ofReal (coefficientDifferenceOpNorm A B x) ≤ coefficientUniformEDist A B :=
  le_iSup (fun y : Cell => ENNReal.ofReal (coefficientDifferenceOpNorm A B y)) x

/-- The real uniform norm of the difference when `coefficientUniformEDist` is finite. -/
def coefficientUniformOpNorm (A B : Field) : ℝ :=
  ⨆ x : Cell, coefficientDifferenceOpNorm A B x

theorem coefficientUniformEDist_toReal (A B : Field) :
    (coefficientUniformEDist A B).toReal = coefficientUniformOpNorm A B := by
  unfold coefficientUniformEDist coefficientUniformOpNorm
  rw [ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  exact congrArg iSup (funext fun x =>
    ENNReal.toReal_ofReal (coefficientDifferenceOpNorm_nonneg A B x))

theorem coefficientUniformEDist_le_of_bound (A B : Field) {r : ℝ}
    (h : ∀ x, coefficientDifferenceOpNorm A B x ≤ r) :
    coefficientUniformEDist A B ≤ ENNReal.ofReal r :=
  iSup_le fun x => ENNReal.ofReal_le_ofReal (h x)

theorem coefficientDifferenceOpNorm_le_uniformOpNorm (A B : Field)
    (hfinite : coefficientUniformEDist A B ≠ ∞) (x : Cell) :
    coefficientDifferenceOpNorm A B x ≤ coefficientUniformOpNorm A B := by
  have hpoint : ENNReal.ofReal (coefficientDifferenceOpNorm A B x) ≤
      coefficientUniformEDist A B := ofReal_pointwise_le_uniformEDist A B x
  simpa only [coefficientUniformEDist_toReal, ENNReal.toReal_ofReal
    (coefficientDifferenceOpNorm_nonneg A B x)] using ENNReal.toReal_mono hfinite hpoint

theorem coefficientUniformOpNorm_nonneg (A B : Field) : 0 ≤ coefficientUniformOpNorm A B := by
  rw [← coefficientUniformEDist_toReal]
  exact ENNReal.toReal_nonneg

theorem coefficientUniformEDist_eq_ofReal (A B : Field)
    (hfinite : coefficientUniformEDist A B ≠ ∞) :
    coefficientUniformEDist A B = ENNReal.ofReal (coefficientUniformOpNorm A B) := by
  rw [← coefficientUniformEDist_toReal, ENNReal.ofReal_toReal hfinite]

/-- Uniform coefficient topology. This structure is explicit, so it leaves
the usual pointwise topology on function types available to existing callers. -/
@[instance_reducible] def coefficientUniformEMetricSpace : EMetricSpace Field where
  edist := coefficientUniformEDist
  edist_self A := by
    simp [coefficientUniformEDist, coefficientDifferenceOpNorm_eq_norm_sub]
  edist_comm A B := by
    unfold coefficientUniformEDist
    congr 1
    funext x
    rw [coefficientDifferenceOpNorm_eq_norm_sub, coefficientDifferenceOpNorm_eq_norm_sub,
      norm_sub_rev]
  edist_triangle A B C := by
    apply iSup_le
    intro x
    rw [coefficientDifferenceOpNorm_eq_norm_sub]
    calc
      ENNReal.ofReal ‖pointwiseCoefficientOperator C x - pointwiseCoefficientOperator A x‖ ≤
          ENNReal.ofReal (‖pointwiseCoefficientOperator C x - pointwiseCoefficientOperator B x‖ +
            ‖pointwiseCoefficientOperator B x - pointwiseCoefficientOperator A x‖) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [dist_eq_norm] using dist_triangle (pointwiseCoefficientOperator C x)
          (pointwiseCoefficientOperator B x) (pointwiseCoefficientOperator A x)
      _ = ENNReal.ofReal (coefficientDifferenceOpNorm B C x) +
            ENNReal.ofReal (coefficientDifferenceOpNorm A B x) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        rw [coefficientDifferenceOpNorm_eq_norm_sub, coefficientDifferenceOpNorm_eq_norm_sub]
      _ ≤ coefficientUniformEDist A B + coefficientUniformEDist B C := by
        exact (add_le_add (ofReal_pointwise_le_uniformEDist B C x)
          (ofReal_pointwise_le_uniformEDist A B x)).trans_eq (add_comm _ _)
  eq_of_edist_eq_zero := by
    intro A B h
    funext x i j
    have hx : ENNReal.ofReal (coefficientDifferenceOpNorm A B x) ≤
        coefficientUniformEDist A B := ofReal_pointwise_le_uniformEDist A B x
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
      coefficientDifferenceOpNorm_eq_norm_sub] at hx
    have hb : pointwiseCoefficientOperator B x = pointwiseCoefficientOperator A x :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hx (norm_nonneg _)))
    have hmat := (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective hb
    exact (congrFun (congrFun hmat i) j).symm

/-- The open ball for the uniform operator distance, expressed with a real radius. -/
def coefficientUniformOpBall (A : Field) (r : ℝ) : Set Field :=
  { B | coefficientUniformEDist B A < ENNReal.ofReal r }

namespace Class57

open Class49

/-- The relative size `50 * ‖B - A#‖∞,op`. The uniform distance is assumed
finite whenever this real-valued parameter is used. -/
def eta (B : Field) : ℝ := 50 * coefficientUniformOpNorm tensor.field B

theorem relativeOrder_of_uniformOpNorm (B : Field)
    (hfinite : coefficientUniformEDist tensor.field B ≠ ∞) :
    Inertia.RelativeOrder tensor.field B (eta B) := by
  have horder := relativeOrder_of_matrix_opNorm_bound (by norm_num : 0 < (1/50 : ℝ))
    (coefficientUniformOpNorm_nonneg tensor.field B) elliptic
    (coefficientDifferenceOpNorm_le_uniformOpNorm tensor.field B hfinite)
  simpa only [eta, div_div_eq_mul_div, div_one, mul_comm] using horder

/-- Relative order on the physical form domain at every real phase. -/
theorem relativeWeakForms_of_uniformOpNorm (B : Field) (hB : BoundedField B)
    (hfinite : coefficientUniformEDist tensor.field B ≠ ∞) (k : Phase) (u : FormVector k) :
    (1-eta B) * (weakForm tensor.field u u).re ≤ (weakForm B u u).re ∧
      (weakForm B u u).re ≤ (1+eta B) * (weakForm tensor.field u u).re :=
  (relativeOrder_of_uniformOpNorm B hfinite).weakForms tensor.boundedField hB u

theorem elliptic_of_eta_lt_one (B : Field)
    (hfinite : coefficientUniformEDist tensor.field B ≠ ∞) (hsmall : eta B < 1) :
    RealElliptic B ((1-eta B)/50) := by
  intro x v
  calc
    ((1-eta B)/50) * (∑ i, v i ^ 2) = (1-eta B) * ((1/50) * ∑ i, v i ^ 2) := by ring
    _ ≤ (1-eta B) * Inertia.matrixValue tensor.field x v :=
      mul_le_mul_of_nonneg_left (elliptic x v) (sub_nonneg.mpr hsmall.le)
    _ ≤ _ := (relativeOrder_of_uniformOpNorm B hfinite x v).1

/-- The same finite real-phase panel and its common gap work for every
perturbation satisfying the literal Class 57 relative norm threshold. -/
theorem exists_uniformOpNorm_panel
    (hbase : NoFlatOn tensor.field (Icc 0 relativeNeighborhoodEnergy)) :
    ∃ (P : Finset Phase) (g : ℝ), 0 < g ∧
      (∀ E ∈ Icc 0 relativeNeighborhoodEnergy, ∃ k ∈ P,
        g ≤ Metric.infDist E (realOperatorSpectrum
          (realFibreOperator tensor.field tensor.boundedField (1/50) (by norm_num) elliptic k))) ∧
      ∀ (B : Field) (_ : BoundedField B) (_ : ∀ x i j, B x i j = B x j i),
        coefficientUniformEDist tensor.field B ≠ ∞ →
        eta B < g / (relativeNeighborhoodEnergy+g) →
        ∀ E ∈ Icc 0 relativeNeighborhoodEnergy, ∃ k ∈ P, ¬ Present B k E := by
  obtain ⟨P,g,hg,hpanel,hnear⟩ := exists_relativeNeighborhood_panel hbase
  refine ⟨P,g,hg,hpanel,fun B hB hsym hfinite hsmall => ?_⟩
  exact hnear B hB hsym (coefficientUniformOpNorm tensor.field B)
    (coefficientUniformOpNorm_nonneg tensor.field B) hsmall
    (coefficientDifferenceOpNorm_le_uniformOpNorm tensor.field B hfinite)

/-- An actual open uniform-operator-norm ball about the reference tensor,
with a common real-phase panel and a positive ellipticity floor throughout. -/
theorem exists_uniformOpNorm_ball
    (hbase : NoFlatOn tensor.field (Icc 0 relativeNeighborhoodEnergy)) :
    ∃ (r : ℝ) (P : Finset Phase), 0 < r ∧
      tensor.field ∈ coefficientUniformOpBall tensor.field r ∧
      @IsOpen Field coefficientUniformEMetricSpace.toUniformSpace.toTopologicalSpace
        (coefficientUniformOpBall tensor.field r) ∧
      ∀ (B : Field) (_ : BoundedField B) (_ : ∀ x i j, B x i j = B x j i),
        B ∈ coefficientUniformOpBall tensor.field r →
        RealElliptic B ((1-eta B)/50) ∧ 0 < (1-eta B)/50 ∧
        ∀ E ∈ Icc 0 relativeNeighborhoodEnergy, ∃ k ∈ P, ¬ Present B k E := by
  obtain ⟨P,g,hg,_,hnear⟩ := exists_uniformOpNorm_panel hbase
  have hM : 0 < relativeNeighborhoodEnergy := by
    unfold relativeNeighborhoodEnergy
    positivity
  let r := g/(relativeNeighborhoodEnergy+g)/50
  have hr : 0 < r := by dsimp [r]; positivity
  have hmem : tensor.field ∈ coefficientUniformOpBall tensor.field r := by
    change coefficientUniformEDist tensor.field tensor.field < ENNReal.ofReal r
    rw [show coefficientUniformEDist tensor.field tensor.field = 0 from
      coefficientUniformEMetricSpace.edist_self _]
    exact ENNReal.ofReal_pos.mpr hr
  have hOpen : @IsOpen Field coefficientUniformEMetricSpace.toUniformSpace.toTopologicalSpace
      (coefficientUniformOpBall tensor.field r) :=
    @Metric.isOpen_eball Field tensor.field coefficientUniformEMetricSpace.toPseudoEMetricSpace
      (ENNReal.ofReal r)
  refine ⟨r,P,hr,hmem,hOpen,fun B hB hsym hball => ?_⟩
  have hd : coefficientUniformEDist tensor.field B < ENNReal.ofReal r := by
    rw [show coefficientUniformEDist tensor.field B = coefficientUniformEDist B tensor.field from
      coefficientUniformEMetricSpace.edist_comm _ _]
    exact hball
  have hfinite := ne_top_of_lt hd
  rw [coefficientUniformEDist_eq_ofReal _ _ hfinite, ENNReal.ofReal_lt_ofReal_iff hr] at hd
  have heta : eta B < g/(relativeNeighborhoodEnergy+g) := by
    unfold eta
    dsimp only [r] at hd
    linarith only [hd]
  have hsmall : eta B < 1 :=
    heta.trans ((div_lt_one (add_pos hM hg)).mpr (by linarith))
  exact ⟨elliptic_of_eta_lt_one B hfinite hsmall, by positivity,
    hnear B hB hsym hfinite heta⟩

/-- The literal transverse cosine has uniform Euclidean operator norm
exactly the absolute value of its amplitude. -/
theorem transverseCosineTensor_uniformOpNorm (ε : ℝ) :
    coefficientUniformOpNorm tensor.field (transverseCosineTensor ε).field = |ε| := by
  have hbound := coefficientUniformEDist_le_of_bound
    tensor.field (transverseCosineTensor ε).field (transverseCosineTensor_opNorm_le ε)
  have hfinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  refine le_antisymm ?_ ?_
  · simpa only [coefficientUniformEDist_toReal, ENNReal.toReal_ofReal (abs_nonneg ε)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  · simpa only [transverseCosineTensor_opNorm_zero] using
      coefficientDifferenceOpNorm_le_uniformOpNorm tensor.field (transverseCosineTensor ε).field
        hfinite 0

end Class57
end PeriodicAcoustic

