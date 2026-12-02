import IgusaTameGenusModuliRatio
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-! # Weierstrass models and the x-ratio at generic full-level points -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve WeierstrassCurve.Affine IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaTameCuspInertia

namespace IgusaTameGenus

noncomputable section

universe u

variable {K F : Type u} [Field K] [Field F] {N : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev fullStructure : fullLevelScheme K N ⟶ Spec (.of K) :=
  (fullLevelSchemeOver K N hN hlevel).hom

/-- A field-valued point of the actual fine scheme is represented by a Weierstrass model
and a marking on it, over the point's field of definition. -/
theorem exists_equation_at_fullLevel (a : Spec (.of F) ⟶ fullLevelScheme K N) :
    ∃ (W : WeierstrassCurve F) (hW : W.IsElliptic),
      letI := hW
      ∃ (α : (ModuliProblem.gamma (Spec (.of K)) N).obj
        (op (fieldModel W (a ≫ fullStructure hN hlevel)))),
        classifyFullLevel α = a := by
  let U := universalFamily K N hN hlevel
  let E := U.baseChangeFunctor.obj (Over.mk a)
  let q := U.baseChangeFunctorHom (Over.mk a)
  obtain ⟨W, hW, e, he, h₀⟩ := E.curve.exists_iso_toEllipticCurveGeom
  let : W.IsElliptic := hW
  let k : fieldModel W (a ≫ fullStructure hN hlevel) ⟶ E :=
    { base := 𝟙 _
      base_structureMap := by
        change 𝟙 _ ≫ a ≫ U.structureMap = _
        rw [Category.id_comp, universalFamily_structureMap]
      total := e.hom
      isPullback := by
        change IsPullback e.hom W.toEllipticCurveGeom.structureMap E.curve.structureMap (𝟙 _)
        exact IsPullback.of_horiz_isIso (fst := e.hom) (g := 𝟙 _)
          ⟨he.trans (Category.comp_id _).symm⟩
      zero_total := h₀.trans (Category.id_comp _).symm }
  let α := (ModuliProblem.gamma (Spec (.of K)) N).map (k ≫ q).op (universalMark K N hN hlevel)
  refine ⟨W, hW, α, ?_⟩
  rw [classifyFullLevel_map, classify_universalMark]
  change (𝟙 _ ≫ a) ≫ 𝟙 _ = a
  simp

section Coefficients

variable {L : Type*} [Field L] (f : F →+* L) {W : WeierstrassCurve F}

attribute [local instance] Classical.decEq

private theorem affineX_mapAlong (P : W.toAffine.Point) :
    affineX (Point.mapAlong f f.injective P) = f (affineX P) := by
  cases P <;> simp [Point.mapAlong, affineX, Point.xRep]

/-- Pulling a Weierstrass model through a coefficient-field embedding pulls the x-ratio
through the same embedding. -/
theorem markedXRatio_mapAlong (P Q : W.toAffine.Point) :
    markedXRatio (Point.mapAlong f f.injective P) (Point.mapAlong f f.injective Q) =
      f (markedXRatio P Q) := by
  unfold markedXRatio
  rw [← Point.mapAlong_add, affineX_mapAlong, affineX_mapAlong, affineX_mapAlong,
    map_div₀, map_sub, map_sub]

end Coefficients

#print axioms exists_equation_at_fullLevel
#print axioms markedXRatio_mapAlong

end

end IgusaTameGenus
