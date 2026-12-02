import IgusaFullLevelUniversal
import IgusaPrincipalMassLevel

/-! # Tame change of marking on the full-level scheme and universal family -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaFullLevelUniversal IgusaPrincipalMass
open scoped MatrixGroups

namespace IgusaTameAction

noncomputable section

universe u

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)

private abbrev P := ModuliProblem.gamma (Spec (.of K)) N
private abbrev U := universalFamily K N hN hlevel
private abbrev α := universalMark K N hN hlevel

/-- Precompose a full marking with a change of basis in the standard level module. -/
def changeMark {E : EllObj (Spec (.of K))} (g : GL (Fin 2) (ZMod N))
    (β : (P (K := K) (N := N)).obj (op E)) :
    (P (K := K) (N := N)).obj (op E) :=
  (ModuliProblem.gammaAction (Spec (.of K)) N (MulOpposite.op g)).asIso.hom.app (op E) β

@[simp] theorem changeMark_one {E : EllObj (Spec (.of K))}
    (β : (P (K := K) (N := N)).obj (op E)) :
    changeMark 1 β = β := by
  simp [changeMark]

theorem changeMark_mul {E : EllObj (Spec (.of K))} (g h : GL (Fin 2) (ZMod N))
    (β : (P (K := K) (N := N)).obj (op E)) :
    changeMark (g * h) β = changeMark h (changeMark g β) := by
  unfold changeMark
  rw [MulOpposite.op_mul, map_mul]
  rfl

theorem changeMark_map {E F : EllObj (Spec (.of K))} (f : E ⟶ F)
    (g : GL (Fin 2) (ZMod N)) (β : (P (K := K) (N := N)).obj (op F)) :
    changeMark g ((P (K := K) (N := N)).map f.op β) =
      (P (K := K) (N := N)).map f.op (changeMark g β) := by
  apply (ModuliProblem.gammaEquiv E).injective
  apply Subtype.ext
  simp [changeMark]

/-- The arrow on the representing elliptic family that changes its universal marking. -/
def familyMap (g : GL (Fin 2) (ZMod N)) : U hN hlevel ⟶ U hN hlevel :=
  (existsUnique_universalFamily K N hN hlevel (changeMark g (α hN hlevel))).exists.choose

theorem familyMap_base (g : GL (Fin 2) (ZMod N)) :
    (familyMap hN hlevel g).base = classifyFullLevel (changeMark g (α hN hlevel)) :=
  (existsUnique_universalFamily K N hN hlevel (changeMark g (α hN hlevel))).exists.choose_spec.1

theorem familyMap_mark (g : GL (Fin 2) (ZMod N)) :
    (P (K := K) (N := N)).map (familyMap hN hlevel g).op (α hN hlevel) =
      changeMark g (α hN hlevel) :=
  (existsUnique_universalFamily K N hN hlevel (changeMark g (α hN hlevel))).exists.choose_spec.2

private theorem eq_familyMap_of_mark (g : GL (Fin 2) (ZMod N))
    (f : U hN hlevel ⟶ U hN hlevel)
    (hf : (P (K := K) (N := N)).map f.op (α hN hlevel) = changeMark g (α hN hlevel)) :
    f = familyMap hN hlevel g := by
  have hb : f.base = classifyFullLevel (changeMark g (α hN hlevel)) := by
    rw [← hf, classifyFullLevel_map, classify_universalMark]
    exact (Category.comp_id _).symm
  exact (existsUnique_universalFamily K N hN hlevel (changeMark g (α hN hlevel))).unique
    ⟨hb, hf⟩ ⟨familyMap_base hN hlevel g, familyMap_mark hN hlevel g⟩

@[simp] theorem familyMap_one :
    familyMap hN hlevel (1 : GL (Fin 2) (ZMod N)) = 𝟙 _ := by
  symm
  apply eq_familyMap_of_mark
  simp

theorem familyMap_mul (g h : GL (Fin 2) (ZMod N)) :
    familyMap hN hlevel (g * h) = familyMap hN hlevel g ≫ familyMap hN hlevel h := by
  symm
  apply eq_familyMap_of_mark
  rw [op_comp, Functor.map_comp]
  change (P (K := K) (N := N)).map (familyMap hN hlevel g).op
    ((P (K := K) (N := N)).map (familyMap hN hlevel h).op (α hN hlevel)) = _
  rw [familyMap_mark, ← changeMark_map, familyMap_mark, changeMark_mul]

/-- Changing the marking is an automorphism of the pointed elliptic family. -/
def familyIso (g : GL (Fin 2) (ZMod N)) : U hN hlevel ≅ U hN hlevel where
  hom := familyMap hN hlevel g
  inv := familyMap hN hlevel g⁻¹
  hom_inv_id := by rw [← familyMap_mul, mul_inv_cancel, familyMap_one]
  inv_hom_id := by rw [← familyMap_mul, inv_mul_cancel, familyMap_one]

/-- The automorphism of the actual full-level modular scheme produced by changing the marking. -/
def schemeIso (g : GL (Fin 2) (ZMod N)) : fullLevelScheme K N ≅ fullLevelScheme K N where
  hom := (familyMap hN hlevel g).base
  inv := (familyMap hN hlevel g⁻¹).base
  hom_inv_id := congrArg EllObj.Hom.base (familyIso hN hlevel g).hom_inv_id
  inv_hom_id := congrArg EllObj.Hom.base (familyIso hN hlevel g).inv_hom_id

@[simp] theorem schemeIso_one :
    (schemeIso hN hlevel (1 : GL (Fin 2) (ZMod N))).hom = 𝟙 _ :=
  congrArg EllObj.Hom.base (familyMap_one hN hlevel)

theorem schemeIso_mul (g h : GL (Fin 2) (ZMod N)) :
    (schemeIso hN hlevel (g * h)).hom =
      (schemeIso hN hlevel g).hom ≫ (schemeIso hN hlevel h).hom :=
  congrArg EllObj.Hom.base (familyMap_mul hN hlevel g h)

@[reassoc] theorem schemeIso_over (g : GL (Fin 2) (ZMod N)) :
    (schemeIso hN hlevel g).hom ≫ (fullLevelSchemeOver K N hN hlevel).hom =
      (fullLevelSchemeOver K N hN hlevel).hom := by
  change (familyMap hN hlevel g).base ≫ (fullLevelSchemeOver K N hN hlevel).hom =
    (fullLevelSchemeOver K N hN hlevel).hom
  rw [← universalFamily_structureMap]
  exact (familyMap hN hlevel g).base_structureMap

@[reassoc] theorem classify_changeMark {E : EllObj (Spec (.of K))}
    (g : GL (Fin 2) (ZMod N)) (β : (P (K := K) (N := N)).obj (op E)) :
    classifyFullLevel (changeMark g β) = classifyFullLevel β ≫ (schemeIso hN hlevel g).hom := by
  obtain ⟨f, hf, _⟩ := existsUnique_universalFamily K N hN hlevel β
  calc
    classifyFullLevel (changeMark g β) =
        f.base ≫ classifyFullLevel (changeMark g (α hN hlevel)) := by
      conv_lhs => rw [← hf.2, changeMark_map, classifyFullLevel_map]
    _ = classifyFullLevel β ≫ (schemeIso hN hlevel g).hom := by
      rw [hf.1, ← familyMap_base hN hlevel g]
      rfl

/-- The right `SL₂(ZMod N)` action is the determinant-one restriction of change of basis. -/
def slAction : SL(2, ZMod N)ᵐᵒᵖ →* Aut (fullLevelScheme K N) where
  toFun g := .of (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL g.unop))
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    simp
  map_mul' g h := by
    apply Aut.ext
    apply Iso.ext
    change (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL ((g * h).unop))).hom =
      (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL h.unop)).hom ≫
        (schemeIso hN hlevel (Matrix.SpecialLinearGroup.toGL g.unop)).hom
    rw [MulOpposite.unop_mul, map_mul, schemeIso_mul]

#print axioms slAction
#print axioms classify_changeMark

end
end IgusaTameAction
