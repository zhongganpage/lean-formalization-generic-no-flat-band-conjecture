import PeriodicAcoustic.Class69LiouvilleSeparatedData

/-! Smoothness of the literal Liouville coefficients on the real cover. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped Matrix ContDiff BigOperators

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

namespace LiouvilleProfiles

/-- Smoothness of the literal one-circle source profiles. -/
structure Smooth (p : LiouvilleProfiles) : Prop where
  u : ContDiff ℝ ∞ (fun x : ℝ => p.u x)
  v : ContDiff ℝ ∞ (fun x : ℝ => p.v x)
  a : ContDiff ℝ ∞ (fun x : ℝ => p.a x)
  b₁ : ContDiff ℝ ∞ (fun x : ℝ => p.b₁ x)
  b₂ : ContDiff ℝ ∞ (fun x : ℝ => p.b₂ x)
  w₁ : ContDiff ℝ ∞ (fun x : ℝ => p.w₁ x)
  w₂ : ContDiff ℝ ∞ (fun x : ℝ => p.w₂ x)
  r₀ : ContDiff ℝ ∞ (fun x : ℝ => p.r₀ x)

variable (p : LiouvilleProfiles)

theorem density_smooth (h : p.Smooth) : ContDiff ℝ ∞ (p.separated.density ∘ torusProjection) := by
  have hC (i : Fin 3) (f : C(UnitAddCircle,ℝ)) (hf : ContDiff ℝ ∞ (fun x : ℝ => f x)) :
      ContDiff ℝ ∞ (fun x : Phase => f (torusProjection x i)) :=
    hf.comp (contDiff_apply ℝ ℝ i)
  have he : p.separated.density ∘ torusProjection = fun x : Phase =>
      p.r₀ (torusProjection x 0)*(p.u (torusProjection x 1)+p.v (torusProjection x 2))+
      p.b₁ (torusProjection x 0)*(p.w₁ (torusProjection x 1)+p.w₂ (torusProjection x 2))+
      p.b₂ (torusProjection x 0)*((p.d₀+p.v (torusProjection x 2))*p.w₁ (torusProjection x 1)+
        (p.d₀-p.u (torusProjection x 1))*p.w₂ (torusProjection x 2)) := by
    funext x
    rw [Function.comp_apply,p.separated_density_eq]
    rfl
  rw [he]
  exact (((hC 0 _ h.r₀).mul ((hC 1 _ h.u).add (hC 2 _ h.v))).add
    ((hC 0 _ h.b₁).mul ((hC 1 _ h.w₁).add (hC 2 _ h.w₂)))).add
    ((hC 0 _ h.b₂).mul (((contDiff_const.add (hC 2 _ h.v)).mul (hC 1 _ h.w₁)).add
      ((contDiff_const.sub (hC 1 _ h.u)).mul (hC 2 _ h.w₂))))

theorem principalField_smooth (h : p.Smooth) (i j : Fin 3) :
    ContDiff ℝ ∞ ((fun x => p.separated.field x i j) ∘ torusProjection) := by
  rw [p.separated_field_eq]
  have hC (k : Fin 3) (f : C(UnitAddCircle,ℝ)) (hf : ContDiff ℝ ∞ (fun x : ℝ => f x)) :
      ContDiff ℝ ∞ (fun x : Phase => f (torusProjection x k)) :=
    hf.comp (contDiff_apply ℝ ℝ k)
  by_cases hij : i = j
  · subst j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact (hC 0 _ h.a).mul ((hC 1 _ h.u).add (hC 2 _ h.v))
    · exact (hC 0 _ h.b₁).add ((hC 0 _ h.b₂).mul (contDiff_const.add (hC 2 _ h.v)))
    · exact (hC 0 _ h.b₁).add ((hC 0 _ h.b₂).mul (contDiff_const.sub (hC 1 _ h.u)))
  · simpa [Function.comp_def,liouvillePrincipalField,hij] using
      (contDiff_const (c := (0:ℝ)) : ContDiff ℝ ∞ (fun _ : Phase => (0:ℝ)))

end LiouvilleProfiles

end PeriodicAcoustic.Class69

