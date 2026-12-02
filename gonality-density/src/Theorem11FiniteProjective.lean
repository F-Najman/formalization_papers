import Theorem11FiniteProjectiveEmbedding
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-! # Projectivity from a finite morphism to the relative projective line -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry

namespace Theorem11

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A finite pencil over a commutative ring gives a projective embedding over
that ring. The pullback of the degree-one twisting sheaf is ample. -/
theorem isProjectiveOver_of_finite_pencil {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (g : X ⟶ projectiveLine R) [IsFinite g]
    [g.IsOver (Spec (.of R))] : X.IsProjectiveOver R := by
  let L : InvertibleSheaf (projectiveLine R) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 1,
      inferInstance⟩
  have hL : (LineBundleClass.mk L).IsAmple :=
    TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R (Fin 2 → R) Nat.one_pos
  have h : (LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L)).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hL.pullback g
  have : IsProper (X ↘ Spec (.of R)) := by rw [← comp_over g (Spec (.of R))]; infer_instance
  exact AffineBase.isProjectiveOver_of_proper_of_ample (f := X ↘ Spec (.of R)) _ h

#print axioms isProjectiveOver_of_finite_pencil

end Theorem11
