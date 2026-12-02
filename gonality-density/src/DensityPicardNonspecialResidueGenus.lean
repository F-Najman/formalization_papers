import DensityPicardNonspecialAffineCoverLift

/-!
# Genus and Euler degree on the nonspecial locus

A nonspecial rank-one line bundle has Euler degree equal to the genus of the
curve, also on a scheme-theoretic residue fibre.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules
open Module (finrank)

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a smooth proper geometrically integral curve over a field, a
nonspecial line bundle with one section has degree equal to the genus. -/
theorem eulerDegree_eq_genus_of_nonspecialRankOne
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (h : IsNonspecialRankOneOnField k L.obj) :
    L.eulerDegree k = (finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) := by
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (X ↘ Spec (.of k))
  let _ := h.2
  rw [InvertibleSheaf.eulerDegree_eq_finrank_sub, h.1, Module.finrank_zero_of_subsingleton,
    finrank_cohomology_zero_trivial_eq_one_of_geometricallyIntegral]
  omega

/-- Genus expressed through structure-sheaf cohomology on the actual
scheme-theoretic fibre. -/
def residueFibreGenus {X S : Scheme.{u}} (f : X ⟶ S) (t : S) : ℕ :=
  let _ := f.fiberOverSpecResidueField t
  finrank (S.residueField t) (Cohomology (InvertibleSheaf.trivial (f.fiber t)).obj 1)

set_option backward.isDefEq.respectTransparency false in
/-- The Euler degree of a nonspecial invertible sheaf on a residue fibre is
the genus of that fibre. -/
theorem eulerDegree_residueFibre_eq_genus_of_nonspecialRankOne
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (L : InvertibleSheaf X) (t : S) (h : IsNonspecialRankOneAt f L.obj t) :
    let _ := f.fiberOverSpecResidueField t
    LineBundleClass.eulerDegree (S.residueField t)
      (LineBundleClass.pullback (f.fiberι t) (LineBundleClass.mk L)) =
      (residueFibreGenus f t : ℤ) := by
  let k := S.residueField t
  let _ := f.fiberOverSpecResidueField t
  let Y := f.fiber t
  have : IsProper (Y ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (pullback.snd f (S.fromSpecResidueField t)))
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f (S.fromSpecResidueField t)))
  have : GeometricallyIntegral (Y ↘ Spec (.of k)) := inferInstanceAs
    (GeometricallyIntegral (pullback.snd f (S.fromSpecResidueField t)))
  change LineBundleClass.eulerDegree k
    (LineBundleClass.pullback (f.fiberι t) (LineBundleClass.mk L)) = _
  rw [LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
  exact eulerDegree_eq_genus_of_nonspecialRankOne ((InvertibleSheaf.pullback (f.fiberι t)).obj L) h

set_option backward.isDefEq.respectTransparency false in
/-- The genus of the residue fibre is preserved by every base change. -/
theorem residueFibreGenus_eq_of_isPullback
    {X S Y T : Scheme.{u}} {f : X ⟶ S} {q : Y ⟶ T} {g : Y ⟶ X} {v : T ⟶ S}
    (h : IsPullback g q f v)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (t : T) :
    residueFibreGenus q t = residueFibreGenus f (v t) := by
  let k := S.residueField (v t)
  let K := T.residueField t
  let : Algebra k K := (v.residueFieldMap t).hom.toAlgebra
  let := f.fiberOverSpecResidueField (v t)
  let := q.fiberOverSpecResidueField t
  let m : q.fiber t ⟶ f.fiber (v t) :=
    pullback.map _ _ _ _ g (Spec.map (v.residueFieldMap t)) v h.w.symm (by simp)
  have hm : IsPullback m (q.fiber t ↘ Spec (.of K)) (f.fiber (v t) ↘ Spec (.of k))
      (Spec.algebraMap k K) :=
    isPullback_fiberToSpecResidueField_of_isPullback h t
  have : IsProper (f.fiber (v t) ↘ Spec (.of k)) := inferInstanceAs
    (IsProper (pullback.snd f (S.fromSpecResidueField (v t))))
  have : SmoothOfRelativeDimension 1 (f.fiber (v t) ↘ Spec (.of k)) := inferInstanceAs
    (SmoothOfRelativeDimension 1 (pullback.snd f (S.fromSpecResidueField (v t))))
  have : ConnectedSpace ↥(f.fiber (v t)) := inferInstance
  exact finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth hm

#print axioms eulerDegree_eq_genus_of_nonspecialRankOne
#print axioms residueFibreGenus
#print axioms eulerDegree_residueFibre_eq_genus_of_nonspecialRankOne
#print axioms residueFibreGenus_eq_of_isPullback

end
end GonalityDensity
