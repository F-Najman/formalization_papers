import IgusaLevelFourComponent
import IgusaTameAction

/-! # Rationality of a translate of the conic component -/

open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower IgusaTameAction
open scoped MatrixGroups

namespace IgusaLevelFour

noncomputable section

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
variable {p : ℕ}

/-- A marked component reached by a change of basis from the conic component
has rational function field over the ground field. -/
def rationalBaseOfTranslate (T : Mark K p 4) (g : GL (Fin 2) (ZMod 4))
    {x : fullLevelScheme K 4}
    (hx : x ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))))
    (hT : T.point ∈ connectedComponent ((schemeIso T.tame T.fine g).hom x)) :
    T.base.functionField ≃ₐ[K] RatFunc K := by
  let x₀ := conicClassifyingMap K (closedPoint (RatFunc K))
  let j : conicComponent K ⟶ fullLevelScheme K 4 :=
    componentInclusion K 4 T.tame T.fine x₀
  let a := schemeIso T.tame T.fine g
  have hj : Set.range j = connectedComponent x := by
    change Set.range (componentOpen K 4 T.tame T.fine x₀).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe, connectedComponent_eq hx]
  have htarget : Set.range T.inclusion = connectedComponent (a.hom x) := by
    change Set.range (componentOpen K 4 T.tame T.fine T.point).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe, connectedComponent_eq hT]
  have hr : Set.range (j ≫ a.hom) = Set.range T.inclusion := by
    change Set.range (a.hom ∘ j) = _
    rw [Set.range_comp, hj, htarget]
    exact a.hom.homeomorph.image_connectedComponent x
  let e := IsOpenImmersion.isoOfRangeEq (j ≫ a.hom) T.inclusion hr
  have he : e.hom ≫ T.inclusion = j ≫ a.hom :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let m : fullLevelScheme K 4 ⟶ Spec (.of K) := (fullLevelSchemeOver K 4 T.tame T.fine).hom
  have hm : a.hom ≫ m = m := schemeIso_over T.tame T.fine g
  let : e.hom.IsOver (Spec (.of K)) := ⟨by
    change e.hom ≫ T.inclusion ≫ m = j ≫ m
    rw [← Category.assoc, he, Category.assoc, hm]⟩
  let b : T.base.functionField ≃ₐ[K] (conicComponent K).functionField :=
    { __ := e.hom.functionFieldEquiv, commutes' := e.hom.functionFieldMap_algebraMap K }
  exact b.trans (conicComponentRational K)

/-- Every such translate of the conic component has gonality one. -/
theorem base_gonality_of_translate (T : Mark K p 4) (g : GL (Fin 2) (ZMod 4))
    {x : fullLevelScheme K 4}
    (hx : x ∈ connectedComponent (conicClassifyingMap K (closedPoint (RatFunc K))))
    (hT : T.point ∈ connectedComponent ((schemeIso T.tame T.fine g).hom x)) :
    gonality K T.base.functionField = 1 :=
  (rationalBaseOfTranslate K T g hx hT).gonality_eq.trans gonality_ratFunc

#print axioms rationalBaseOfTranslate
#print axioms base_gonality_of_translate

end

end IgusaLevelFour
