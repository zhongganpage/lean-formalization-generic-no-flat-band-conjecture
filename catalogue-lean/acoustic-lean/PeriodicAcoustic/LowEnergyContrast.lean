import PeriodicAcoustic.CornerFreeShells

/-! Joining strictly overlapping free-shell comparison intervals gives the
eleven contrast windows in the low-energy catalogue. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic

private def cornerShellChainEndpoint : ℤ → List (Fin 3 × Fin 4) → ℤ
  | x, [] => x
  | _, (r,m)::tail => cornerShellChainEndpoint (cornerShellPair r m).2 tail

private def cornerShellChainOverlaps (a b : ℝ) : ℤ → List (Fin 3 × Fin 4) → Prop
  | _, [] => True
  | x, (r,m)::tail => b*((cornerShellPair r m).1 : ℝ) < a*(x : ℝ) ∧
      cornerShellChainOverlaps a b (cornerShellPair r m).2 tail

private theorem noFlatOn_of_cornerShellChain (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (L : List (Fin 3 × Fin 4)) (x : ℤ)
    (hbase : NoFlatOn A (Ico 0 (a*Real.pi^2*(x : ℝ))))
    (hoverlap : cornerShellChainOverlaps a b x L) :
    NoFlatOn A (Ico 0 (a*Real.pi^2*(cornerShellChainEndpoint x L : ℝ))) := by
  induction L generalizing x with
  | nil => exact hbase
  | cons y L ih =>
    obtain ⟨r,m⟩ := y
    obtain ⟨hleft, hrest⟩ := hoverlap
    refine ih (cornerShellPair r m).2 ?_ hrest
    intro E hE
    by_cases h : E < a*Real.pi^2*(x : ℝ)
    · exact hbase E ⟨hE.1,h⟩
    · have h₁ : b*Real.pi^2*((cornerShellPair r m).1 : ℝ) < a*Real.pi^2*(x : ℝ) := by
        simpa only [mul_right_comm] using mul_lt_mul_of_pos_right hleft (sq_pos_of_pos Real.pi_pos)
      exact ⟨halfPeriodPhase m, omitted_between_cornerShellPair A hA hsym ha.le hb hell hupper r m
        (h₁.trans_le (le_of_not_gt h)) hE.2⟩

/-- The eleven contrasts in order of increasing covered energy. -/
def lowEnergyStrictContrast : Fin 11 → ℚ :=
  ![4, 5/2, 2, 11/8, 4/3, 13/10, 14/11, 19/16, 20/17, 7/6, 22/19]

/-- The corresponding open upper endpoints, in units of `aπ²`. -/
def lowEnergyContrastEndpoint : Fin 11 → ℤ :=
  ![5, 6, 11, 12, 13, 14, 19, 20, 21, 22, 27]

private def lowEnergyShellChain : List (Fin 3 × Fin 4) :=
  [(0,1), (0,2), (0,3), (1,0), (1,1), (1,2), (1,3), (2,0), (2,1), (2,2), (2,3)]

private theorem cornerShellChainEndpoint_lowEnergy (i : Fin 11) :
    cornerShellChainEndpoint 4 (lowEnergyShellChain.take (i.val+1)) =
      lowEnergyContrastEndpoint i := by
  fin_cases i <;> decide

/-- A strict contrast inequality gives the corresponding connected window
from the bottom of the spectrum, including zero and excluding the top.
All overlaps are kept strict. -/
theorem noFlatOn_lowEnergyStrictContrast (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (i : Fin 11) (hi : b < (lowEnergyStrictContrast i : ℝ)*a) :
    NoFlatOn A (Ico 0 (a*Real.pi^2*(lowEnergyContrastEndpoint i : ℝ))) := by
  rw [← cornerShellChainEndpoint_lowEnergy]
  apply noFlatOn_of_cornerShellChain A hA hsym ha hb hell hupper
  · convert low_energy_noFlatOn A a ha hA hell using 2
    push_cast
    ring
  · fin_cases i <;>
      norm_num [lowEnergyStrictContrast, lowEnergyShellChain, cornerShellChainOverlaps,
        cornerShellPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hi ⊢
    all_goals
      repeat' constructor
      all_goals linarith only [hi, ha]

/-- The only joining level that needs a separate argument at each exact
contrast bound. The level is in units of `aπ²`. -/
def lowEnergyContrastJoinLevel : Fin 11 → ℤ :=
  ![4, 5, 6, 11, 12, 13, 14, 19, 20, 21, 22]

private def lowEnergyFinalPair (i : Fin 11) : Fin 3 × Fin 4 :=
  lowEnergyShellChain.get ⟨i.val,i.isLt⟩

private theorem cornerShellChainEndpoint_before_final (i : Fin 11) :
    cornerShellChainEndpoint 4 (lowEnergyShellChain.take i.val) = lowEnergyContrastJoinLevel i := by
  fin_cases i <;> decide

private theorem lowEnergyFinalPair_upper (i : Fin 11) :
    (cornerShellPair (lowEnergyFinalPair i).1 (lowEnergyFinalPair i).2).2 =
      lowEnergyContrastEndpoint i := by
  fin_cases i <;> decide

private theorem lowEnergyFinalPair_overlap (i : Fin 11) :
    lowEnergyStrictContrast i *
      ((cornerShellPair (lowEnergyFinalPair i).1 (lowEnergyFinalPair i).2).1 : ℚ) =
        (lowEnergyContrastJoinLevel i : ℚ) := by
  fin_cases i <;> decide +kernel

/-- With a nonstrict contrast assumption, it suffices to exclude the
single joining energy at the exact contrast bound. Every earlier
overlap is still strict. -/
theorem noFlatOn_lowEnergyContrast_of_join (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hell : RealElliptic A a) (hupper : ∀ x (z : Phase),
      (∑ i, ∑ j, A x i j * (z i*z j)) ≤ b * ∑ i, z i^2)
    (i : Fin 11) (hi : b ≤ (lowEnergyStrictContrast i : ℝ)*a)
    (hjoin : b = (lowEnergyStrictContrast i : ℝ)*a →
      ¬ Flat A (a*Real.pi^2*(lowEnergyContrastJoinLevel i : ℝ))) :
    NoFlatOn A (Ico 0 (a*Real.pi^2*(lowEnergyContrastEndpoint i : ℝ))) := by
  by_cases hlt : b < (lowEnergyStrictContrast i : ℝ)*a
  · exact noFlatOn_lowEnergyStrictContrast A hA hsym ha hb hell hupper i hlt
  have hEq := le_antisymm hi (le_of_not_gt hlt)
  have hprev : NoFlatOn A (Ico 0 (a*Real.pi^2*(lowEnergyContrastJoinLevel i : ℝ))) := by
    rw [← cornerShellChainEndpoint_before_final]
    apply noFlatOn_of_cornerShellChain A hA hsym ha hb hell hupper
    · convert low_energy_noFlatOn A a ha hA hell using 2
      push_cast
      ring
    · fin_cases i <;>
        norm_num [lowEnergyStrictContrast, lowEnergyShellChain, cornerShellChainOverlaps,
          cornerShellPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at hi ⊢
      all_goals
        repeat' constructor
        all_goals linarith only [hi, ha]
  let p := lowEnergyFinalPair i
  let s := (cornerShellPair p.1 p.2).1
  let x := a*Real.pi^2*(lowEnergyContrastJoinLevel i : ℝ)
  intro E hE
  rcases lt_trichotomy E x with hE₁ | hE₂ | hE₃
  · exact hprev E ⟨hE.1,hE₁⟩
  · exact (not_forall.mp (hE₂ ▸ hjoin hEq))
  · refine ⟨halfPeriodPhase p.2, omitted_between_cornerShellPair A hA hsym ha.le hb hell hupper
      p.1 p.2 ?_ ?_⟩
    · have hmain : ((lowEnergyStrictContrast i : ℚ) * (s : ℚ) : ℝ) =
          (lowEnergyContrastJoinLevel i : ℝ) := by exact_mod_cast lowEnergyFinalPair_overlap i
      push_cast at hmain
      calc
        _ = (a*Real.pi^2)*((lowEnergyStrictContrast i : ℝ)*(s : ℝ)) := by
          change b*Real.pi^2*(s : ℝ) = _
          rw [hEq]
          ring
        _ = x := by rw [hmain]
        _ < E := hE₃
    · rw [show (cornerShellPair p.1 p.2).2 = lowEnergyContrastEndpoint i from lowEnergyFinalPair_upper i]
      exact hE.2

end PeriodicAcoustic
