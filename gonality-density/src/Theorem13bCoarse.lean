import Theorem13bOrbits
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Basic

/-! # The supersingular points in the coarse noncuspidal modular quotient -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal NajmanSupersingular
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {K : Type} [Field K] {N : ℕ} [NeZero N] (hn : (N : K) ≠ 0) (hl : 3 ≤ N)
variable (G : Subgroup (GL (Fin 2) (ZMod N)))

local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv

def fullAction : Gᵐᵒᵖ →* Aut (fullLevelScheme K N) where
  toFun g := .of (schemeIso hn hl g.unop.val)
  map_one' := by apply Aut.ext; apply Iso.ext; exact schemeIso_one hn hl
  map_mul' g h := by apply Aut.ext; apply Iso.ext; exact schemeIso_mul hn hl h.unop.val g.unop.val

abbrev coarseOpen := InvariantQuotient.quotient (fullAction hn hl G)
abbrev coarseProjection : fullLevelScheme K N ⟶ coarseOpen hn hl G :=
  InvariantQuotient.projection _ (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hn hl G))

@[reassoc] theorem changeMark_projection (g : G) :
    (schemeIso hn hl g.val).hom ≫ coarseProjection hn hl G = coarseProjection hn hl G :=
  InvariantQuotient.asIso_hom_projection (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hn hl G))
    (MulOpposite.op g)

abbrev coarseStructure : coarseOpen hn hl G ⟶ Spec (.of K) :=
  InvariantQuotient.desc (fullAction hn hl G) (fullLevelSchemeOver K N hn hl).hom
    (fun g ↦ schemeIso_over hn hl g.unop.val)

@[reassoc] theorem coarseProjection_structure : coarseProjection hn hl G ≫ coarseStructure hn hl G =
    (fullLevelSchemeOver K N hn hl).hom :=
  InvariantQuotient.projection_desc (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hn hl G)) _ _

/-- Scalar changes of basis descend to the coarse quotient since they commute with G. -/
def scalarMap (u : (ZMod N)ˣ) : coarseOpen hn hl G ⟶ coarseOpen hn hl G :=
  let a := Matrix.GeneralLinearGroup.scalar (Fin 2) u
  InvariantQuotient.desc (fullAction hn hl G) ((schemeIso hn hl a).hom ≫ coarseProjection hn hl G)
    (by intro g
        change (schemeIso hn hl g.unop.val).hom ≫ _ = _
        rw [← Category.assoc, ← schemeIso_mul, ← Matrix.GeneralLinearGroup.scalar_commute,
          schemeIso_mul, Category.assoc, changeMark_projection])

@[reassoc] theorem coarseProjection_scalarMap (u : (ZMod N)ˣ) :
    coarseProjection hn hl G ≫ scalarMap hn hl G u =
      (schemeIso hn hl (Matrix.GeneralLinearGroup.scalar (Fin 2) u)).hom ≫ coarseProjection hn hl G :=
by unfold scalarMap; apply InvariantQuotient.projection_desc

def coarseDiamond (u : (ZMod N)ˣ) : coarseOpen hn hl G ≅ coarseOpen hn hl G where
  hom := scalarMap hn hl G u
  inv := scalarMap hn hl G u⁻¹
  hom_inv_id := by
    apply InvariantQuotient.hom_ext (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hn hl G))
    rw [coarseProjection_scalarMap_assoc, coarseProjection_scalarMap, ← Category.assoc,
      ← schemeIso_mul, ← map_mul, mul_inv_cancel, map_one, schemeIso_one, Category.id_comp,
      Category.comp_id]
  inv_hom_id := by
    apply InvariantQuotient.hom_ext (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hn hl G))
    rw [coarseProjection_scalarMap_assoc, coarseProjection_scalarMap, ← Category.assoc,
      ← schemeIso_mul, ← map_mul, inv_mul_cancel, map_one, schemeIso_one, Category.id_comp,
      Category.comp_id]

variable [IsAlgClosed K] [DecidableEq K] {p : ℕ} (ζ : Additive (rootsOfUnity N K))

private theorem det_eq_one_of_same_pairing (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (x y : SupersingularPoints K p N hn ζ) (g : GL (Fin 2) (ZMod N))
    (h : x.val ≫ (schemeIso hn hl g).hom = y.val) : Matrix.GeneralLinearGroup.det g = 1 := by
  obtain ⟨s,a,ha⟩ := x.property
  obtain ⟨t,b,hb⟩ := y.property
  have he : classifyFullLevel (changeMark g a.val) = classifyFullLevel b.val := by
    rw [classify_changeMark hn hl, ha, h, hb]
  obtain ⟨f,hf,hm⟩ := (classifyFullLevel_eq_iff hn hl rfl rfl (changeMark g a.val) b.val (𝟙 _)).mp
    (he.trans (Category.id_comp _).symm)
  have heq : fullLevelWeilPairing s.equation N hn (changeMark g a.val) = ζ := by
    rw [← hm, fullLevelWeilPairing_map f hf, b.property]
  rw [pairing_changeMark, a.property] at heq
  have h₁ : hζ.zmodEquivRootsOfUnity 1 = ζ := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simpa using hζ.coe_zmodEquivRootsOfUnity_apply_natCast 1
  apply Units.ext
  apply hζ.zmodEquivRootsOfUnity.injective
  change hζ.zmodEquivRootsOfUnity _ = hζ.zmodEquivRootsOfUnity (1 : ZMod N)
  have hc (z : ZMod N) : z • ζ = hζ.zmodEquivRootsOfUnity z :=
    (congrArg (z • ·) h₁.symm).trans (by rw [← ZMod.map_smul hζ.zmodEquivRootsOfUnity, smul_eq_mul, mul_one])
  exact (hc _).symm.trans (heq.trans h₁.symm)

/-- The orbits counted on one Weil pairing fibre embed into the actual quotient scheme. -/
def coarseOrbitEmbedding (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    SupersingularGOrbits (p := p) hn hl ζ G ↪
      {x : Spec (.of K) ⟶ coarseOpen hn hl G // x ≫ coarseStructure hn hl G = 𝟙 _} := by
  let _ := orientedSectionAction (p := p) hn hl ζ G
  let point (x : SupersingularPoints K p N hn ζ) :
      {z : Spec (.of K) ⟶ coarseOpen hn hl G // z ≫ coarseStructure hn hl G = 𝟙 _} :=
    ⟨x.val ≫ coarseProjection hn hl G, by rw [Category.assoc, coarseProjection_structure]
                                          exact supersingularPoint_overField K p N hn ζ hl x⟩
  refine ⟨Quotient.lift point ?_, ?_⟩
  · intro x y ⟨g,hg⟩
    subst x
    apply Subtype.ext
    change (y.val ≫ (schemeIso hn hl _).hom) ≫ coarseProjection hn hl G = _
    rw [Category.assoc, changeMark_projection hn hl G
      (⟨Matrix.SpecialLinearGroup.toGL g.val⁻¹, by simpa using G.inv_mem g.property⟩ : G)]
  · intro a b
    refine Quotient.inductionOn₂ a b fun x y h ↦ ?_
    have he : y.val ≫ coarseProjection hn hl G = x.val ≫ coarseProjection hn hl G :=
      (congrArg Subtype.val h).symm
    obtain ⟨g,hg⟩ := InvariantQuotient.exists_comp_eq_of_comp_projection_eq
      (InvariantQuotient.hasInvariantAffineCover_of_isAffine (σ := fullAction hn hl G)) he
    change y.val ≫ (schemeIso hn hl g.unop.val).hom = x.val at hg
    have hd := det_eq_one_of_same_pairing hn hl ζ hζ y x g.unop.val hg
    obtain ⟨m,hm⟩ : g.unop.val ∈ Matrix.SpecialLinearGroup.toGL.range := by
      rwa [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    have hmG : Matrix.SpecialLinearGroup.toGL m ∈ G := hm ▸ g.unop.property
    apply Quotient.sound
    refine ⟨⟨m⁻¹, by change Matrix.SpecialLinearGroup.toGL m⁻¹ ∈ G; simpa using G.inv_mem hmG⟩, ?_⟩
    apply Subtype.ext
    change y.val ≫ (schemeIso hn hl (Matrix.SpecialLinearGroup.toGL (m⁻¹)⁻¹)).hom = x.val
    simpa only [inv_inv, hm] using hg

#print axioms coarseDiamond
#print axioms coarseOrbitEmbedding
end
end Theorem13
