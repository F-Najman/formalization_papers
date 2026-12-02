import IgusaAuxiliaryOrdinary
import TauCeti.AlgebraicGeometry.ModularCurve.TatePoint

/-! # The sheaf of primitive Igusa sections as an elliptic moduli problem -/

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaOrdinaryScheme IgusaPrimitiveChart IgusaPrimitiveDivisor IgusaChartAction
open MonoidalCategory MonObj

namespace IgusaAuxiliaryOrdinary

noncomputable section

universe u

variable {B : Scheme.{u}} (p : ℕ) [Fact p.Prime] (hB : (p : Γ(B, ⊤)) = 0)

abbrev ellipticChar (E : EllObj B) : (p : Γ(E.base, ⊤)) = 0 :=
  Scheme.natCast_eq_zero_of_hom E.structureMap hB

/-- The scheme of primitive Verschiebung points of an elliptic family. -/
abbrev primitiveScheme (E : EllObj B) (n : ℕ) :=
  (primitiveIdeal E.curve p (ellipticChar p hB E) n).subscheme

/-- A primitive section is a section of the primitive Verschiebung divisor. -/
def PrimitiveSection (n : ℕ) (E : EllObj B) :=
  {s : E.base ⟶ primitiveScheme p hB E n //
    s ≫ structureMap E.curve p (ellipticChar p hB E) n = 𝟙 _}

variable {E F G : EllObj B}

/-- Cartesian comparison of the primitive divisors associated to a morphism of elliptic families. -/
def familyPrimitiveMap (n : ℕ) (f : E ⟶ F) :
    primitiveScheme p hB E n ⟶ primitiveScheme p hB F n :=
  primitiveProjection ⟨f.total, f.isPullback, f.zero_total⟩ p (ellipticChar p hB F) n

theorem familyPrimitiveMap_isPullback (n : ℕ) (f : E ⟶ F) :
    IsPullback (familyPrimitiveMap p hB n f)
      (structureMap E.curve p (ellipticChar p hB E) n)
      (structureMap F.curve p (ellipticChar p hB F) n) f.base :=
  primitiveProjection_isPullback ⟨f.total, f.isPullback, f.zero_total⟩ p (ellipticChar p hB F) n

@[simp] theorem familyPrimitiveMap_id (n : ℕ) :
    familyPrimitiveMap p hB n (𝟙 E) = 𝟙 _ := by
  let P : FamilyPullback E.curve E.curve (𝟙 E.base) :=
    ⟨(𝟙 E : E ⟶ E).total, (𝟙 E : E ⟶ E).isPullback, (𝟙 E : E ⟶ E).zero_total⟩
  let σ := familyPrimitiveMap p hB n (𝟙 E)
  have : IsIso σ := (familyPrimitiveMap_isPullback p hB n (𝟙 E)).isIso_fst_of_isIso
    (show IsIso (𝟙 E.base) from inferInstance)
  have h : σ = σ ≫ σ :=
    IgusaTameAction.primitiveProjection_comp p (by simp) P P P (by
      change 𝟙 E.curve.carrier = 𝟙 E.curve.carrier ≫ 𝟙 E.curve.carrier
      simp) (ellipticChar p hB E) n
  exact (cancel_mono σ).mp (h.symm.trans (Category.id_comp σ).symm)

theorem familyPrimitiveMap_comp (n : ℕ) (f : E ⟶ F) (g : F ⟶ G) :
    familyPrimitiveMap p hB n (f ≫ g) =
      familyPrimitiveMap p hB n f ≫ familyPrimitiveMap p hB n g := by
  let P : FamilyPullback E.curve F.curve f.base := ⟨f.total, f.isPullback, f.zero_total⟩
  let Q : FamilyPullback F.curve G.curve g.base := ⟨g.total, g.isPullback, g.zero_total⟩
  let R : FamilyPullback E.curve G.curve (f ≫ g).base :=
    ⟨(f ≫ g).total, (f ≫ g).isPullback, (f ≫ g).zero_total⟩
  let W : FamilyPullback G.curve G.curve (𝟙 G : G ⟶ G).base :=
    ⟨(𝟙 G : G ⟶ G).total, (𝟙 G : G ⟶ G).isPullback, (𝟙 G : G ⟶ G).zero_total⟩
  have H := primitiveProjection_square P Q R W p (ellipticChar p hB G)
    (show f.base ≫ g.base = (f ≫ g).base ≫ (𝟙 G : G ⟶ G).base from (Category.comp_id _).symm)
    (show f.total ≫ g.total = R.proj ≫ W.proj from (Category.comp_id _).symm) n
  change familyPrimitiveMap p hB n f ≫ familyPrimitiveMap p hB n g =
    familyPrimitiveMap p hB n (f ≫ g) ≫ familyPrimitiveMap p hB n (𝟙 G) at H
  simpa only [familyPrimitiveMap_id, Category.comp_id] using H.symm

/-- Transport a primitive section to the pullback elliptic family. -/
def pullbackPrimitiveSection (n : ℕ) (f : E ⟶ F) (s : PrimitiveSection p hB n F) :
    PrimitiveSection p hB n E :=
  let H := familyPrimitiveMap_isPullback p hB n f
  let h : (f.base ≫ s.1) ≫ structureMap F.curve p (ellipticChar p hB F) n = 𝟙 _ ≫ f.base := by
    simp only [Category.assoc, s.2, Category.comp_id, Category.id_comp]
  ⟨H.lift (f.base ≫ s.1) (𝟙 _) h, H.lift_snd _ _ _⟩

@[reassoc] theorem pullbackPrimitiveSection_fac (n : ℕ) (f : E ⟶ F)
    (s : PrimitiveSection p hB n F) :
    (pullbackPrimitiveSection p hB n f s).1 ≫ familyPrimitiveMap p hB n f = f.base ≫ s.1 :=
  (familyPrimitiveMap_isPullback p hB n f).lift_fst _ _ _

@[simp] theorem pullbackPrimitiveSection_id (n : ℕ) (s : PrimitiveSection p hB n E) :
    pullbackPrimitiveSection p hB n (𝟙 E) s = s := by
  apply Subtype.ext
  simpa only [familyPrimitiveMap_id, Category.comp_id, EllObj.id_base, Category.id_comp] using
    pullbackPrimitiveSection_fac p hB n (𝟙 E) s

theorem pullbackPrimitiveSection_comp (n : ℕ) (f : E ⟶ F) (g : F ⟶ G)
    (s : PrimitiveSection p hB n G) :
    pullbackPrimitiveSection p hB n (f ≫ g) s =
      pullbackPrimitiveSection p hB n f (pullbackPrimitiveSection p hB n g s) := by
  apply Subtype.ext
  apply (familyPrimitiveMap_isPullback p hB n (f ≫ g)).hom_ext
  · rw [pullbackPrimitiveSection_fac, familyPrimitiveMap_comp, ← Category.assoc,
      pullbackPrimitiveSection_fac, Category.assoc, pullbackPrimitiveSection_fac]
    exact Category.assoc _ _ _
  · exact (pullbackPrimitiveSection p hB n (f ≫ g) s).2.trans
      (pullbackPrimitiveSection p hB n f (pullbackPrimitiveSection p hB n g s)).2.symm

/-- Sections on a pulled-back elliptic family are exactly the points in the indicated
scheme fibre of the primitive cover. -/
def primitiveSectionEquivFibre (n : ℕ) (f : E ⟶ F) :
    PrimitiveSection p hB n E ≃
      {x : E.base ⟶ primitiveScheme p hB F n //
        x ≫ structureMap F.curve p (ellipticChar p hB F) n = f.base} :=
  let H := familyPrimitiveMap_isPullback p hB n f
  { toFun := fun s ↦ ⟨s.1 ≫ familyPrimitiveMap p hB n f, by
      rw [Category.assoc, H.w, ← Category.assoc, s.2, Category.id_comp]⟩
    invFun := fun x ↦
      let h : x.1 ≫ structureMap F.curve p (ellipticChar p hB F) n = 𝟙 _ ≫ f.base :=
        x.2.trans (Category.id_comp _).symm
      ⟨H.lift x.1 (𝟙 _) h, H.lift_snd _ _ _⟩
    left_inv := fun s ↦ Subtype.ext (H.hom_ext
      (H.lift_fst _ _ _) ((H.lift_snd _ _ _).trans s.2.symm))
    right_inv := fun x ↦ Subtype.ext (H.lift_fst _ _ _) }

/-- The primitive Verschiebung section is a moduli decoration functorial in pointed
cartesian elliptic families. Its ordinary geometric fibres consist of generators. -/
def primitiveSectionProblem (n : ℕ) : ModuliProblem B where
  obj E := ULift.{u + 1} (PrimitiveSection p hB n E.unop)
  map f := TypeCat.ofHom fun s ↦ ⟨pullbackPrimitiveSection p hB n f.unop s.down⟩
  map_id _ := by
    ext s
    exact pullbackPrimitiveSection_id p hB n s.down
  map_comp f g := by
    ext s
    exact pullbackPrimitiveSection_comp p hB n g.unop f.unop s.down

#print axioms primitiveSectionProblem
#print axioms pullbackPrimitiveSection_fac
#print axioms primitiveSectionEquivFibre

end
end IgusaAuxiliaryOrdinary
