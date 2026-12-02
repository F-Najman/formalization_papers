import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points

/-! # The x-coordinate ratio of a full marking -/

open AlgebraicGeometry CategoryTheory
open WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaTameGenus

noncomputable section

variable {F : Type*} [Field F] {W : WeierstrassCurve F}
attribute [local instance] Classical.decEq

/-- The affine x-coordinate, totalized at the point at infinity. -/
def affineX (P : W.toAffine.Point) : F := P.xRep 0

@[simp]
theorem affineX_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    affineX (Point.some x y h) = x := rfl

theorem affineX_eq_iff {P Q : W.toAffine.Point} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    affineX P = affineX Q ↔ P = Q ∨ P = -Q := by
  rw [← Point.xRep_eq_xRep_iff]
  refine ⟨fun h => funext fun i => ?_, fun h => congrFun h 0⟩
  fin_cases i
  · exact h
  · cases P <;> cases Q <;> simp_all [← Point.zero_def]

/-- The modular function on two marked points, evaluated on a Weierstrass model. -/
def markedXRatio (P Q : W.toAffine.Point) : F :=
  (affineX P - affineX Q) / (affineX P - affineX (P + P))

theorem markedXRatio_denominator_ne_zero (P : W.toAffine.Point)
    (h₂ : P + P ≠ 0) (h₃ : P + P + P ≠ 0) :
    affineX P - affineX (P + P) ≠ 0 := by
  have hP : P ≠ 0 := by
    intro h
    apply h₂
    simp [h]
  rw [sub_ne_zero]
  intro hx
  rcases (affineX_eq_iff hP h₂).mp hx with h | h
  · apply hP
    exact (add_left_cancel (show P + 0 = P + P by simpa only [add_zero] using h)).symm
  · exact h₃ ((congrArg (fun Q => P + P + Q) h).trans (add_neg_cancel _))

theorem markedXRatio_ne_zero (P Q : W.toAffine.Point) (hQ : Q ≠ 0)
    (h₂ : P + P ≠ 0) (h₃ : P + P + P ≠ 0) (hpq : P ≠ Q) (hpq' : P ≠ -Q) :
    markedXRatio P Q ≠ 0 := by
  have hP : P ≠ 0 := by
    intro h
    apply h₂
    simp [h]
  apply div_ne_zero _ (markedXRatio_denominator_ne_zero P h₂ h₃)
  rw [sub_ne_zero]
  exact fun h => (not_or.mpr ⟨hpq, hpq'⟩) ((affineX_eq_iff hP hQ).mp h)

/-- A common affine change of the three x-coordinates leaves their ratio unchanged. -/
theorem affineCoordinateRatio_eq (u r xP xQ x₂P : F) (hu : u ≠ 0) :
    ((u * xP + r) - (u * xQ + r)) / ((u * xP + r) - (u * x₂P + r)) =
      (xP - xQ) / (xP - x₂P) := by
  rw [show (u * xP + r) - (u * xQ + r) = u * (xP - xQ) by ring,
    show (u * xP + r) - (u * x₂P + r) = u * (xP - x₂P) by ring]
  exact mul_div_mul_left _ _ hu

/-- A pointed isomorphism of projective Weierstrass models induces a common affine
change on the x-coordinates of all affine-valued sections. -/
theorem exists_affineX_change_of_projModelIso {W' : WeierstrassCurve F}
    (e : W.projModel ≅ W'.projModel) (he : e.hom ≫ W'.projModelOver = W.projModelOver)
    (hzero : W.projModelZero ≫ e.hom = W'.projModelZero) :
    ∃ (u r : F), u ≠ 0 ∧
      ∀ {x y x' y' : F} (h : W.toAffine.Equation x y) (h' : W'.toAffine.Equation x' y'),
        W.projModelAffinePoint h ≫ e.hom = W'.projModelAffinePoint h' →
        x' = u * x + r := by
  obtain ⟨C, ⟨hC, hmap⟩, _⟩ :=
    existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom e he hzero
  refine ⟨(C.u : F) ^ 2, C.r, pow_ne_zero _ C.u.ne_zero, ?_⟩
  intro x y x' y' h h' hf
  rw [hmap, ← Category.assoc, projModelAffinePoint_eqToHom _ hC.symm,
    projModelAffinePoint_projModelVariableChangeIso_hom, projModelAffinePoint_inj] at hf
  exact hf.1.symm

#print axioms markedXRatio_ne_zero
#print axioms affineCoordinateRatio_eq
#print axioms exists_affineX_change_of_projModelIso

end

end IgusaTameGenus
