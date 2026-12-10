import PeriodicAcoustic.Class97CrossingObstruction

/-! A full-rank Fourier shift prevents either choice of axial half cut. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Class97

theorem exists_affineMarking_crossing
    (C M : Matrix (Fin 3) (Fin 3) ℂ) (hC : Cᵀ = C) (hdC : C.det ≠ 0)
    (hdM : M.det ≠ 0) (ζ : ℂ) (hζ : ζ ≠ 0) (a cut : ℤ) (ha : a ≠ 0)
    (axial shift₁ shift₂ : ℂ) :
    ∃ n x y : ℤ, ((n < cut ∧ cut ≤ n+a) ∨ (n+a < cut ∧ cut ≤ n)) ∧
      crossingEntry (ζ • (M*C*Mᵀ)) ((n+a : ℤ) + axial) ((n : ℤ) + axial) shift₁ shift₂ x y ≠ 0 := by
  let D := ζ • (M*C*Mᵀ)
  have hD : Dᵀ = D := by
    simp only [D, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hC, Matrix.mul_assoc]
  have hDsym : D 2 1 = D 1 2 := (congrFun (congrFun hD 1) 2)
  have hDet : D.det ≠ 0 := by
    unfold D
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (pow_ne_zero _ hζ) (mul_ne_zero (mul_ne_zero hdM hdC) hdM)
  have hex : ∃ n : ℤ, (n < cut ∧ cut ≤ n+a) ∨ (n+a < cut ∧ cut ≤ n) := by
    by_cases hp : 0 < a
    · exact ⟨cut-1, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨cut, Or.inr ⟨by omega, le_rfl⟩⟩
  obtain ⟨n,hn⟩ := hex
  obtain ⟨x,y,hxy⟩ := exists_crossing_of_det_ne_zero D hDsym hDet
    ((n+a : ℤ) + axial) ((n : ℤ) + axial) shift₁ shift₂
  exact ⟨n,x,y,hn,hxy⟩

end PeriodicAcoustic.Class97
