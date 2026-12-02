import DensityPicardCartierEvaluation
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-!
# Nonspecial fibre conditions under arbitrary base change

The rank-one nonspecial condition is intrinsic to a relative line bundle.
On changing the parameter scheme, each fibre is replaced by a field
extension of its original fibre, so the condition pulls back exactly.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry
open Scheme Scheme.Modules Module

namespace GonalityDensity

noncomputable section

universe u

/-- Nonspecial and rank one on a specified scheme over a field. -/
def IsNonspecialRankOneOnField (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (M : X.Modules) : Prop :=
  finrank k (Cohomology M 0) = 1 ∧ Subsingleton (Cohomology M 1)

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of K))]

theorem isNonspecialRankOneOnField_iff_of_iso {M N : X.Modules} (e : M ≅ N) :
    IsNonspecialRankOneOnField k M ↔ IsNonspecialRankOneOnField k N := by
  unfold IsNonspecialRankOneOnField
  rw [finrank_cohomology_congr k e 0, subsingleton_cohomology_congr e 1]

/-- A field extension preserves and reflects the nonspecial rank-one condition. -/
theorem isNonspecialRankOneOnField_iff_of_isPullback
    {g : Y ⟶ X} (h : IsPullback g (Y ↘ Spec (.of K)) (X ↘ Spec (.of k)) (Spec.algebraMap k K))
    [CompactSpace X] [QuasiSeparatedSpace X] (M : X.Modules)
    [M.IsQuasicoherent] [Module.Finite k (Cohomology M 1)] :
    IsNonspecialRankOneOnField K ((Scheme.Modules.pullback g).obj M) ↔
      IsNonspecialRankOneOnField k M := by
  have : FiniteDimensional K (Cohomology ((Scheme.Modules.pullback g).obj M) 1) :=
    finiteDimensional_cohomology_pullback_of_isPullback h M 1
  unfold IsNonspecialRankOneOnField
  rw [finrank_cohomology_pullback_eq_of_isPullback h M 0,
    ← Module.finrank_zero_iff (R := K) (M := Cohomology ((Scheme.Modules.pullback g).obj M) 1),
    ← Module.finrank_zero_iff (R := k) (M := Cohomology M 1),
    finrank_cohomology_pullback_eq_of_isPullback h M 1]

end FieldExtension

section Relative

variable {X S : Scheme.{u}}

/-- The nonspecial rank-one condition on the actual scheme-theoretic fibre. -/
def IsNonspecialRankOneAt (f : X ⟶ S) (M : X.Modules) (t : S) : Prop :=
  let := f.fiberOverSpecResidueField t
  IsNonspecialRankOneOnField (S.residueField t)
    ((Scheme.Modules.pullback (f.fiberι t)).obj M)

set_option backward.isDefEq.respectTransparency false in
/-- After arbitrary base change, the rank-one nonspecial locus is the preimage
of the original rank-one nonspecial locus. -/
theorem isNonspecialRankOneAt_iff_of_isPullback
    {Y T : Scheme.{u}} {f : X ⟶ S} {q : Y ⟶ T} {v : T ⟶ S} {g : Y ⟶ X}
    (h : IsPullback g q f v)
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (t : T) :
    IsNonspecialRankOneAt q ((Scheme.Modules.pullback g).obj M) t ↔
      IsNonspecialRankOneAt f M (v t) := by
  let k := S.residueField (v t)
  let K := T.residueField t
  let : Algebra k K := (v.residueFieldMap t).hom.toAlgebra
  let := f.fiberOverSpecResidueField (v t)
  let := q.fiberOverSpecResidueField t
  let m : q.fiber t ⟶ f.fiber (v t) :=
    pullback.map _ _ _ _ g (Spec.map (v.residueFieldMap t)) v h.w.symm (by simp)
  have hm₀ :
      (q.fiberι t ≫ g) = m ≫ f.fiberι (v t) := by
    dsimp [m, Scheme.Hom.fiberι]
    simp
  have hm : IsPullback m (q.fiber t ↘ Spec (.of K)) (f.fiber (v t) ↘ Spec (.of k))
      (Spec.algebraMap k K) :=
    isPullback_fiberToSpecResidueField_of_isPullback h t
  let I := (Scheme.Modules.pullback (f.fiberι (v t))).obj M
  have hp : IsProper (f.fiber (v t) ↘ Spec (.of k)) := inferInstanceAs
    (IsProper (pullback.snd f (S.fromSpecResidueField (v t))))
  have : SmoothOfRelativeDimension 1 (f.fiber (v t) ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd f (S.fromSpecResidueField (v t))))
  have : IsIntegral (f.fiber (v t)) := inferInstance
  have : ConnectedSpace (f.fiber (v t)) := inferInstance
  have : CompactSpace (f.fiber (v t)) := QuasiCompact.compactSpace_of_compactSpace
    (f.fiber (v t) ↘ Spec (.of k))
  have : QuasiSeparatedSpace (f.fiber (v t)) := quasiSeparatedSpace_of_quasiSeparated
    (f.fiber (v t) ↘ Spec (.of k))
  have : FiniteDimensional k (Cohomology I 1) :=
    finiteDimensional_cohomology_of_smooth_of_connected k I 1
  let e : (Scheme.Modules.pullback (q.fiberι t)).obj ((Scheme.Modules.pullback g).obj M) ≅
      (Scheme.Modules.pullback m).obj I :=
    (Scheme.Modules.pullbackComp (q.fiberι t) g).app M ≪≫
      (Scheme.Modules.pullbackCongr hm₀).app M ≪≫
      ((Scheme.Modules.pullbackComp m (f.fiberι (v t))).app M).symm
  exact (isNonspecialRankOneOnField_iff_of_iso (k := K) e).trans
    (isNonspecialRankOneOnField_iff_of_isPullback hm I)

end Relative

#print axioms isNonspecialRankOneOnField_iff_of_iso
#print axioms isNonspecialRankOneOnField_iff_of_isPullback
#print axioms isNonspecialRankOneAt_iff_of_isPullback

end
end GonalityDensity
