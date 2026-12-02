import IgusaTameAction
import IgusaChartActionBaseChange

/-! # Lifting changes of the tame marking to the primitive Igusa levels -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaPrimitiveChart IgusaPrimitiveDivisor
open IgusaChartAction
open scoped MatrixGroups

namespace IgusaTameAction

noncomputable section

universe u

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev U := universalFamily K N hN hlevel

/-- The change of marking is a pointed cartesian self-map of the universal elliptic family. -/
def familyPullback (g : GL (Fin 2) (ZMod N)) :
    FamilyPullback (U hN hlevel).curve (U hN hlevel).curve (schemeIso hN hlevel g).hom :=
  ⟨(familyMap hN hlevel g).total, (familyMap hN hlevel g).isPullback,
    (familyMap hN hlevel g).zero_total⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The characteristic-p relation on the full-level base. -/
abbrev charFullLevel : (p : Γ((U hN hlevel).base, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom (U hN hlevel).structureMap
    (Scheme.natCast_spec_eq_zero (p := p) (.of K))

/-- The primitive Igusa cover over the tame full-level scheme. -/
abbrev primitiveLevel (n : ℕ) :=
  (primitiveIdeal (U hN hlevel).curve p (charFullLevel hN hlevel p) n).subscheme

/-- The map of a primitive Igusa level induced by changing the tame marking. -/
def primitiveMap (g : GL (Fin 2) (ZMod N)) (n : ℕ) :
    primitiveLevel hN hlevel p n ⟶ primitiveLevel hN hlevel p n :=
  primitiveProjection (familyPullback hN hlevel g) p (charFullLevel hN hlevel p) n

theorem primitiveMap_isPullback (g : GL (Fin 2) (ZMod N)) (n : ℕ) :
    let i := structureMap (U hN hlevel).curve p (charFullLevel hN hlevel p) n
    IsPullback (primitiveMap hN hlevel p g n) i i (schemeIso hN hlevel g).hom :=
  primitiveProjection_isPullback (familyPullback hN hlevel g) p (charFullLevel hN hlevel p) n

/-- The lifted self-map of each primitive Igusa level is an automorphism. -/
def primitiveIso (g : GL (Fin 2) (ZMod N)) (n : ℕ) :
    primitiveLevel hN hlevel p n ≅ primitiveLevel hN hlevel p n :=
  letI : IsIso (primitiveMap hN hlevel p g n) :=
    (primitiveMap_isPullback hN hlevel p g n).isIso_fst_of_isIso (schemeIso hN hlevel g).isIso_hom
  asIso (primitiveMap hN hlevel p g n)

/-- The primitive automorphisms commute with the successive forgetful morphisms. -/
@[reassoc] theorem primitiveIso_forget (g : GL (Fin 2) (ZMod N)) (n : ℕ) :
    let f := primitiveForget (U hN hlevel).curve p (charFullLevel hN hlevel p) n
    (primitiveIso hN hlevel p g (n + 1)).hom ≫ f =
      f ≫ (primitiveIso hN hlevel p g n).hom :=
  primitiveProjection_forget (familyPullback hN hlevel g) p (charFullLevel hN hlevel p) n

/-- The lifted automorphism lies over the change of marking on the tame modular scheme. -/
@[reassoc] theorem primitiveIso_over (g : GL (Fin 2) (ZMod N)) (n : ℕ) :
    let i := structureMap (U hN hlevel).curve p (charFullLevel hN hlevel p) n
    (primitiveIso hN hlevel p g n).hom ≫ i = i ≫ (schemeIso hN hlevel g).hom :=
  (primitiveMap_isPullback hN hlevel p g n).w

private theorem twisted_proj_comp {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {a b c : S ⟶ S} (ha : c = a ≫ b)
    (P : FamilyPullback E E a) (Q : FamilyPullback E E b) (R : FamilyPullback E E c)
    (hR : R.proj = P.proj ≫ Q.proj) (hS : (p : Γ(S, ⊤)) = 0) :
    (R.twisted p hS).proj = (P.twisted p hS).proj ≫ (Q.twisted p hS).proj := by
  let t := S.frobenius p hS
  let e := E.baseChangeIso t
  let m₁ := pullback.map E.structureMap t E.structureMap t P.proj a a
    P.cartesian.w.symm (Scheme.frobenius_naturality _ hS a)
  let m₂ := pullback.map E.structureMap t E.structureMap t Q.proj b b
    Q.cartesian.w.symm (Scheme.frobenius_naturality _ hS b)
  let m₃ := pullback.map E.structureMap t E.structureMap t R.proj c c
    R.cartesian.w.symm (Scheme.frobenius_naturality _ hS c)
  have hm : m₁ ≫ m₂ = m₃ := by
    apply pullback.hom_ext <;>
      simp [m₁, m₂, m₃, Category.assoc, pullback.map, ha, hR]
  change e.hom ≫ m₃ ≫ e.inv = (e.hom ≫ m₁ ≫ e.inv) ≫ e.hom ≫ m₂ ≫ e.inv
  simp only [← hm, Category.assoc, Iso.inv_hom_id_assoc]

private theorem tower_proj_comp {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {a b c : S ⟶ S} (ha : c = a ≫ b)
    (P : FamilyPullback E E a) (Q : FamilyPullback E E b) (R : FamilyPullback E E c)
    (hR : R.proj = P.proj ≫ Q.proj) (hS : (p : Γ(S, ⊤)) = 0) (r : ℕ) :
    (R.tower p hS r).proj = (P.tower p hS r).proj ≫ (Q.tower p hS r).proj := by
  induction r with
  | zero => exact hR
  | succ r ih => exact twisted_proj_comp p ha _ _ _ ih hS

set_option backward.isDefEq.respectTransparency false in
/-- Composing pointed family comparisons composes their maps on primitive levels. -/
theorem primitiveProjection_comp {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {a b c : S ⟶ S} (ha : c = a ≫ b)
    (P : FamilyPullback E E a) (Q : FamilyPullback E E b) (R : FamilyPullback E E c)
    (hR : R.proj = P.proj ≫ Q.proj) (hS : (p : Γ(S, ⊤)) = 0) (n : ℕ) :
    primitiveProjection R p hS n = primitiveProjection P p hS n ≫ primitiveProjection Q p hS n := by
  let j := (primitiveIdeal E p hS n).subschemeι
  apply (cancel_mono j).mp
  have hp : primitiveProjection P p hS n ≫ j = j ≫ (P.tower p hS (n + 1)).proj :=
    primitiveProjection_ι P p hS n
  have hq : primitiveProjection Q p hS n ≫ j = j ≫ (Q.tower p hS (n + 1)).proj :=
    primitiveProjection_ι Q p hS n
  have hr : primitiveProjection R p hS n ≫ j = j ≫ (R.tower p hS (n + 1)).proj :=
    primitiveProjection_ι R p hS n
  rw [hr, Category.assoc, hq, ← Category.assoc, hp, Category.assoc]
  exact congrArg (j ≫ ·) (tower_proj_comp p ha P Q R hR hS (n + 1))

/-- The change-of-basis group law holds on every primitive level. -/
theorem primitiveMap_mul (g h : GL (Fin 2) (ZMod N)) (n : ℕ) :
    primitiveMap hN hlevel p (g * h) n =
      primitiveMap hN hlevel p g n ≫ primitiveMap hN hlevel p h n :=
  primitiveProjection_comp p (schemeIso_mul hN hlevel g h)
    _ _ _ (congrArg EllObj.Hom.total (familyMap_mul hN hlevel g h)) (charFullLevel hN hlevel p) n

@[simp] theorem primitiveMap_one (n : ℕ) :
    primitiveMap hN hlevel p (1 : GL (Fin 2) (ZMod N)) n = 𝟙 _ := by
  let e := primitiveIso hN hlevel p (1 : GL (Fin 2) (ZMod N)) n
  change e.hom = 𝟙 _
  have : IsIso e.hom := e.isIso_hom
  apply (cancel_mono e.hom).mp
  change primitiveMap hN hlevel p 1 n ≫ primitiveMap hN hlevel p 1 n =
    𝟙 _ ≫ primitiveMap hN hlevel p 1 n
  simpa only [one_mul, Category.id_comp] using
    (primitiveMap_mul hN hlevel p (1 : GL (Fin 2) (ZMod N)) 1 n).symm

/-- The compatible determinant-one right action on the primitive Igusa level. -/
def primitiveSLAction (n : ℕ) : SL(2, ZMod N)ᵐᵒᵖ →* Aut (primitiveLevel hN hlevel p n) where
  toFun g := .of (primitiveIso hN hlevel p (Matrix.SpecialLinearGroup.toGL g.unop) n)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    change primitiveMap hN hlevel p (Matrix.SpecialLinearGroup.toGL (1 : SL(2, ZMod N))) n = 𝟙 _
    rw [map_one, primitiveMap_one]
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    change primitiveMap hN hlevel p (Matrix.SpecialLinearGroup.toGL ((g * h).unop)) n =
      primitiveMap hN hlevel p (Matrix.SpecialLinearGroup.toGL h.unop) n ≫
        primitiveMap hN hlevel p (Matrix.SpecialLinearGroup.toGL g.unop) n
    rw [MulOpposite.unop_mul, map_mul, primitiveMap_mul]

#print axioms primitiveSLAction

#print axioms primitiveIso_forget

end
end IgusaTameAction
