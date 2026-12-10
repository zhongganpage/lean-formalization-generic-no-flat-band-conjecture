import PeriodicAcoustic.WeakFibre
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith

/-! Exact arithmetic of the 21 R159 inertia enclosures. The original energy
coordinate is e = E/π². Physical omission uses a hypothesis on each enclosure;
the arithmetic statements do not assume the claimed matrix comparisons. -/

namespace PeriodicAcoustic.Inertia.R159

structure Row where
  lo100 : ℕ
  hi100 : ℕ
  pt : ℕ
  px : ℕ
  pz : ℕ
  axialRadius : ℕ
  ritzRadius : ℕ
  commonCount : ℕ
  upperDim : ℕ
  lowerDim : ℕ
  upperResidual : ℕ
  lowerResidual : ℕ

/-- The three separate phase digits preserve codes such as 088. -/
def row : Fin 21 → Row :=
  ![⟨8280, 8311, 8, 8, 8, 33, 26, 360, 14416, 18224, 6419, 13825⟩,
    ⟨8310, 8334, 0, 8, 8, 32, 26, 374, 14416, 17680, 8349, 29022⟩,
    ⟨8334, 8338, 0, 0, 0, 32, 27, 371, 14685, 17355, 9660, 10799⟩,
    ⟨8337, 8414, 0, 0, 8, 32, 27, 370, 15070, 17810, 10893, 13047⟩,
    ⟨8414, 8448, 0, 8, 8, 32, 27, 382, 16170, 19110, 11829, 16169⟩,
    ⟨8448, 8468, 8, 0, 0, 33, 27, 386, 14685, 17889, 26262, 12424⟩,
    ⟨8468, 8490, 0, 0, 0, 32, 27, 381, 14685, 17355, 9729, 12671⟩,
    ⟨8489, 8513, 0, 8, 8, 32, 27, 386, 16170, 19110, 11825, 17882⟩,
    ⟨8512, 8551, 0, 0, 8, 32, 27, 386, 15070, 17810, 10766, 11812⟩,
    ⟨8551, 8572, 0, 8, 8, 32, 27, 388, 15730, 18590, 10986, 17360⟩,
    ⟨8572, 8595, 0, 0, 0, 32, 27, 389, 14685, 17355, 10077, 11534⟩,
    ⟨8594, 8637, 0, 8, 8, 33, 27, 392, 15730, 19162, 25701, 15916⟩,
    ⟨8637, 8681, 0, 0, 8, 33, 27, 392, 15290, 18626, 12614, 13016⟩,
    ⟨8681, 8690, 0, 0, 0, 33, 27, 397, 14685, 17889, 9614, 12485⟩,
    ⟨8690, 8731, 0, 0, 8, 33, 27, 394, 15290, 18626, 11250, 13037⟩,
    ⟨8731, 8757, 0, 8, 8, 33, 27, 404, 15730, 19162, 10306, 14732⟩,
    ⟨8757, 8770, 0, 0, 0, 33, 27, 405, 14685, 17889, 10682, 12659⟩,
    ⟨8770, 8782, 0, 8, 8, 33, 27, 406, 15730, 19162, 12543, 16858⟩,
    ⟨8782, 8827, 0, 0, 0, 33, 27, 407, 14685, 17889, 9708, 13961⟩,
    ⟨8827, 8832, 0, 0, 8, 33, 27, 404, 15290, 18626, 11145, 15024⟩,
    ⟨8832, 8880, 0, 8, 8, 33, 27, 412, 15730, 19162, 11923, 20063⟩]

def scale : ℚ := 583680000

def lower (i : Fin 21) : ℚ :=
  (row i).lo100 / 100 - (32768 - ((row i).upperResidual : ℚ)) / scale

def upper (i : Fin 21) : ℚ :=
  (row i).hi100 / 100 + ((if i = 1 then 65536 else 32768) - ((row i).lowerResidual : ℚ)) / scale

def radius : ℚ := 23105 / 98618582893

def endpoint : ℚ := 8880 / 100 + 12705 / scale

def floor (i : Fin 21) : ℚ :=
  (2 * ((row i).axialRadius + 1 : ℚ) - ((row i).pt : ℚ) / 8)^2 / 50

def shrunkLower (r : ℚ) (i : Fin 21) : ℚ := (1 + r) * lower i
def shrunkUpper (r : ℚ) (i : Fin 21) : ℚ := (1 - r) * upper i

/-- Twenty-one separate strict checks for the omitted axial tail. -/
theorem exterior_floors : ∀ i, upper i + 1/8 < floor i := by decide +kernel

theorem final_edge : upper 20 = endpoint := by decide +kernel

theorem endpoint_positive (i : Fin 21) : 0 < lower i ∧ 0 < upper i := by
  exact (show ∀ j, 0 < lower j ∧ 0 < upper j by decide +kernel) i

private theorem cover_chain {n : ℕ} (l u : Fin (n + 1) → ℝ)
    (hj : ∀ j : Fin n, l j.succ ≤ u j.castSucc) (i : Fin (n + 1)) :
    ∀ x, l 0 ≤ x → x ≤ u i → ∃ j, l j ≤ x ∧ x ≤ u j := by
  induction i using Fin.induction with
  | zero => exact fun x hl hu => ⟨0, hl, hu⟩
  | succ j ih =>
    intro x hl hu
    by_cases h : x ≤ u j.castSucc
    · exact ih x hl h
    · exact ⟨j.succ, (hj j).trans (le_of_not_ge h), hu⟩

/-- Verified connected coverage by the numerical enclosure intervals,
including their last directed endpoint. -/
theorem covers_raw (x : ℝ) (hl : (8280 : ℝ)/100 ≤ x) (hu : x ≤ (endpoint : ℝ)) :
    ∃ i, (lower i : ℝ) ≤ x ∧ x ≤ (upper i : ℝ) := by
  have join : ∀ j : Fin 20, lower j.succ ≤ upper j.castSucc := by decide +kernel
  have left : lower 0 ≤ 8280/100 := by decide +kernel
  apply cover_chain (n := 20) (fun i => (lower i : ℝ)) (fun i => (upper i : ℝ))
    (fun j => by exact_mod_cast join j) 20 x
  · exact le_trans (by simpa using (Rat.cast_le (K := ℝ)).2 left) hl
  · simpa only [final_edge] using hu

/-- The target [82.80,88.80] still has a covering phase when each gap
is contracted by the relative-form comparison with parameter r ≤ radius. -/
theorem covers_shrunk (r x : ℝ) (hr : r ≤ (radius : ℝ))
    (hl : (8280 : ℝ)/100 ≤ x) (hu : x ≤ (8880 : ℝ)/100) :
    ∃ i, (1 + r) * (lower i : ℝ) ≤ x ∧ x ≤ (1-r) * (upper i : ℝ) := by
  have join : ∀ j : Fin 20, shrunkLower radius j.succ ≤ shrunkUpper radius j.castSucc := by decide +kernel
  have left : shrunkLower radius 0 ≤ 8280/100 := by decide +kernel
  have right : 8880/100 ≤ shrunkUpper radius 20 := by decide +kernel
  obtain ⟨i, hi, hj⟩ := cover_chain (n := 20) (fun i => (shrunkLower radius i : ℝ))
    (fun i => (shrunkUpper radius i : ℝ)) (fun j => by exact_mod_cast join j) 20 x
    ((show (shrunkLower radius 0 : ℝ) ≤ 8280/100 by simpa using (Rat.cast_le (K := ℝ)).2 left).trans hl)
    (hu.trans (by simpa using (Rat.cast_le (K := ℝ)).2 right))
  have hpos := endpoint_positive i
  have h1 : 0 ≤ (lower i : ℝ) := by exact_mod_cast hpos.1.le
  have h2 : 0 ≤ (upper i : ℝ) := by exact_mod_cast hpos.2.le
  simp only [shrunkLower, shrunkUpper, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_one] at hi hj
  exact ⟨i, (mul_le_mul_of_nonneg_right (by linarith) h1).trans hi,
    hj.trans (mul_le_mul_of_nonneg_right (by linarith) h2)⟩

/-- For every larger radius the meeting point of rows 5 and 6 is uncovered.
This is sharpness for the supplied enclosures under this shrinkage rule. -/
theorem radius_optimal (r : ℝ) (hr : (radius : ℝ) < r) :
    ∃ x : ℝ, (8280 : ℝ)/100 ≤ x ∧ x ≤ (8880 : ℝ)/100 ∧
      ∀ i, ¬ ((1+r) * (lower i : ℝ) ≤ x ∧ x ≤ (1-r) * (upper i : ℝ)) := by
  let t := shrunkUpper radius 4
  have hlo : 8280/100 ≤ t := by decide +kernel
  have hhi : t ≤ 8880/100 := by decide +kernel
  have hex : ∀ i, t ≤ shrunkLower radius i ∨ shrunkUpper radius i ≤ t := by decide +kernel
  refine ⟨(t : ℝ), by simpa using (Rat.cast_le (K := ℝ)).2 hlo, by simpa using (Rat.cast_le (K := ℝ)).2 hhi, ?_⟩
  intro i h
  have h1 : 0 < (lower i : ℝ) := by exact_mod_cast (endpoint_positive i).1
  have h2 : 0 < (upper i : ℝ) := by exact_mod_cast (endpoint_positive i).2
  rcases hex i with hL | hU
  · have ha : (t : ℝ) ≤ (1+(radius : ℝ)) * (lower i : ℝ) := by exact_mod_cast hL
    exact (not_lt_of_ge h.1) (ha.trans_lt (mul_lt_mul_of_pos_right (by linarith) h1))
  · have ha : (1-(radius : ℝ)) * (upper i : ℝ) ≤ (t : ℝ) := by exact_mod_cast hU
    exact (not_lt_of_ge h.2) ((mul_lt_mul_of_pos_right (by linarith) h2).trans_le ha)

/-- A conditional physical join. Each row is a hypothesis about the actual
weak fibre rather than a fact inferred from its listed count or residual. -/
theorem noFlat_of_row_omissions (A : Field)
    (hprev : ∀ x : ℝ, 0 ≤ x → x ≤ 8280/100 → ∃ k, ¬ Present A k (Real.pi^2*x))
    (hrow : ∀ i (x : ℝ), (lower i : ℝ) ≤ x → x ≤ (upper i : ℝ) →
      ∃ k, ¬ Present A k (Real.pi^2*x))
    (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ (endpoint : ℝ)) : ∃ k, ¬ Present A k (Real.pi^2*x) := by
  by_cases h : x ≤ 8280/100
  · exact hprev x hx h
  · obtain ⟨i, hl, hr⟩ := covers_raw x (le_of_not_ge h) hu
    exact hrow i x hl hr

end PeriodicAcoustic.Inertia.R159
