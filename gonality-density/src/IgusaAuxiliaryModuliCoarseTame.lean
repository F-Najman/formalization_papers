import IgusaAuxiliaryModuliSmall
import IgusaAuxiliaryModuliQuotient
import IgusaAuxiliaryModuliMarked

/-! # The coarse tame modular quotient for a small retained level -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaMarkedTower IgusaTameAction IsLocalRing
open scoped MatrixGroups

namespace IgusaAuxiliaryModuli

noncomputable section

open Matrix

variable {K : Type} [Field K] [IsAlgClosed K] {p N M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] [NeZero M] (T : Mark K p M) (hs : T.Stable) (hNM : N ∣ M)

/-- The determinant-one kernel of reduction at the retained tame level. -/
abbrev smallKernel : Subgroup SL(2, ZMod M) :=
  (SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N))).ker

/-- The actual scheme action of the congruence kernel on the chosen full-level component. -/
def smallSchemeAction : smallKernel hNM →* Aut T.base where
  toFun g := Aut.of (componentIso T.tame T.fine T.point hs g.val⁻¹)
  map_one' := Aut.ext (Iso.ext (by
    change componentMap T.tame T.fine T.point hs (1 : SL(2, ZMod M))⁻¹ = 𝟙 _
    rw [inv_one, componentMap_one]))
  map_mul' g h := Aut.ext (Iso.ext (by
    change componentMap T.tame T.fine T.point hs (g.val * h.val)⁻¹ =
      componentMap T.tame T.fine T.point hs h.val⁻¹ ≫ componentMap T.tame T.fine T.point hs g.val⁻¹
    rw [_root_.mul_inv_rev, componentMap_mul]))

/-- The affine invariant quotient of the actual fine tame component. -/
abbrev tameCoarse := affineSchemeQuotient (smallSchemeAction T hs hNM)

/-- The projection from the fine tame component to its small-level coarse scheme. -/
abbrev tameCoarseπ := affineSchemeQuotientπ (smallSchemeAction T hs hNM)

private instance componentAffine : IsAffine T.base :=
  component_affine K M T.tame T.fine T.point

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
theorem componentMap_baseMap (g : SL(2, ZMod M)) :
    componentMap T.tame T.fine T.point hs g ≫ T.baseMap = T.baseMap := by
  let m : fullLevelScheme K M ⟶ Spec (.of K) := (fullLevelSchemeOver K M T.tame T.fine).hom
  let a := (schemeIso T.tame T.fine (SpecialLinearGroup.toGL g)).hom
  have H : componentMap T.tame T.fine T.point hs g ≫ T.inclusion = T.inclusion ≫ a :=
    componentMap_over T.tame T.fine T.point hs g
  have Ha : a ≫ m = m := schemeIso_over T.tame T.fine _
  change componentMap T.tame T.fine T.point hs g ≫ T.inclusion ≫ m = T.inclusion ≫ m
  rw [← Category.assoc, H, Category.assoc, Ha]

omit [NeZero N] [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem action_baseMap (g : smallKernel hNM) :
    (smallSchemeAction T hs hNM g).asIso.hom ≫ T.baseMap = T.baseMap :=
  componentMap_baseMap T hs g.val⁻¹

omit [NeZero N] [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The quotient projection is finite. -/
theorem tameCoarseπ_finite : IsFinite (tameCoarseπ T hs hNM) := by
  have : LocallyOfFiniteType T.baseMap :=
    (component_finiteType_quasiSeparated K M T.tame T.fine T.point).1
  exact affineSchemeQuotientπ_finite (smallSchemeAction T hs hNM) T.baseMap (action_baseMap T hs hNM)

/-- The quotient has the ground-field structure induced by the fine moduli scheme. -/
def tameCoarseBase : tameCoarse T hs hNM ⟶ Spec (.of K) :=
  (affineSchemeQuotient_universal (smallSchemeAction T hs hNM) T.baseMap
    (action_baseMap T hs hNM)).exists.choose

omit [NeZero N] [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] theorem tameCoarseπ_base :
    tameCoarseπ T hs hNM ≫ tameCoarseBase T hs hNM = T.baseMap :=
  (affineSchemeQuotient_universal _ _ (action_baseMap T hs hNM)).exists.choose_spec

private abbrev S := Spec (.of K)
private abbrev overField (E : EllipticCurveGeom (S (K := K))) : EllObj (S (K := K)) :=
  EllObj.mk _ (𝟙 _) E

private abbrev Marks (E : EllipticCurveGeom (S (K := K))) (d : ℕ) [NeZero d] :=
  (gamma (S (K := K)) d).obj (op (overField E))

variable (hN : (N : K) ≠ 0) (h4M : 4 ≤ M)
private abbrev restrictMark {E : EllipticCurveGeom (S (K := K))} (α : Marks E M) : Marks E N :=
  (restrictLevel hNM hN T.tame).app _ α

/-- The point on the chosen component classified by this higher marking. -/
def componentSection {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) : S (K := K) ⟶ T.base :=
  IsOpenImmersion.lift T.inclusion (classifyFullLevel α) (by
    rintro z ⟨y, rfl⟩
    rw [Subsingleton.elim y (closedPoint K)]
    have hy := hα
    rw [← componentOpen_coe K M T.tame T.fine T.point] at hy
    exact ⟨⟨_, hy⟩, rfl⟩)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] theorem componentSection_inclusion
    {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    componentSection T α hα ≫ T.inclusion = classifyFullLevel α :=
  IsOpenImmersion.lift_fac _ _ _

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
theorem componentSection_base {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    componentSection T α hα ≫ T.baseMap = 𝟙 _ := by
  let m : fullLevelScheme K M ⟶ S (K := K) := (fullLevelSchemeOver K M T.tame T.fine).hom
  change componentSection T α hα ≫ T.inclusion ≫ m = 𝟙 _
  rw [componentSection_inclusion_assoc]
  exact classifyFullLevel_comp_structure T.tame T.fine α

private abbrev J : componentFamily K M T.tame T.fine T.point ⟶ universalFamily K M T.tame T.fine :=
  (universalFamily K M T.tame T.fine).baseChangeFunctorHom (Over.mk T.inclusion)

/-- The universal level structure on the elliptic family over the chosen component. -/
def componentUniversalMark :
    (gamma (S (K := K)) M).obj (op (componentFamily K M T.tame T.fine T.point)) :=
  (gamma (S (K := K)) M).map (J T).op (universalMark K M T.tame T.fine)

/-- The classifying cartesian arrow from an elliptic curve with a high tame marking lying on
the chosen component. -/
def componentClassifyFamily {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    overField E ⟶ componentFamily K M T.tame T.fine T.point :=
  let f := (existsUnique_universalFamily K M T.tame T.fine α).exists.choose
  EllObj.Hom.lift (J T) f (componentSection T α hα)
    ((componentSection_inclusion T α hα).trans
      (existsUnique_universalFamily K M T.tame T.fine α).exists.choose_spec.1.symm)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[simp] theorem componentClassifyFamily_base {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    (componentClassifyFamily T α hα).base = componentSection T α hα := rfl

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[simp] theorem componentClassifyFamily_mark {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    (gamma (S (K := K)) M).map (componentClassifyFamily T α hα).op (componentUniversalMark T) = α := by
  let f := (existsUnique_universalFamily K M T.tame T.fine α).exists.choose
  have hf : componentClassifyFamily T α hα ≫ J T = f := EllObj.Hom.lift_comp _ _ _ _
  rw [componentUniversalMark, ← Functor.map_comp_apply, ← op_comp, hf]
  exact (existsUnique_universalFamily K M T.tame T.fine α).exists.choose_spec.2

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The mark uniquely determines the classifying arrow to the chosen component. -/
theorem eq_componentClassifyFamily_of_mark {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
    (f : overField E ⟶ componentFamily K M T.tame T.fine T.point)
    (hf : (gamma (S (K := K)) M).map f.op (componentUniversalMark T) = α) :
    f = componentClassifyFamily T α hα := by
  let g := componentClassifyFamily T α hα
  have hcomp (k : overField E ⟶ componentFamily K M T.tame T.fine T.point)
      (hk : (gamma (S (K := K)) M).map k.op (componentUniversalMark T) = α) :
      (k ≫ J T).base = classifyFullLevel α ∧
        (gamma (S (K := K)) M).map (k ≫ J T).op (universalMark K M T.tame T.fine) = α := by
    have hm : (gamma (S (K := K)) M).map (k ≫ J T).op
        (universalMark K M T.tame T.fine) = α := by
      rw [op_comp, Functor.map_comp_apply]
      exact hk
    use ?_, hm
    have hb := classifyFullLevel_map (k ≫ J T) (universalMark K M T.tame T.fine)
    rw [hm, classify_universalMark] at hb
    exact (hb.trans (Category.comp_id _)).symm
  have he : f ≫ J T = g ≫ J T :=
    (existsUnique_universalFamily K M T.tame T.fine α).unique (hcomp f hf)
      (hcomp g (componentClassifyFamily_mark T α hα))
  apply EllObj.hom_ext_of_comp (J T) he
  apply (cancel_mono T.inclusion).mp
  exact congrArg EllObj.Hom.base he

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- The classifying arrow is equivariant for change of an auxiliary marking. -/
theorem componentClassifyFamily_changeMark {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) (g : SL(2, ZMod M))
    (hβ : classifyFullLevel (changeMark (SpecialLinearGroup.toGL g) α) (closedPoint K) ∈
      connectedComponent T.point) :
    componentClassifyFamily T α hα ≫ componentFamilyMap T.tame T.fine T.point hs g =
      componentClassifyFamily T (changeMark (SpecialLinearGroup.toGL g) α) hβ := by
  let A := gamma (S (K := K)) M
  let k := componentFamilyMap T.tame T.fine T.point hs g
  let v := familyMap T.tame T.fine (SpecialLinearGroup.toGL g)
  have he : k ≫ J T = J T ≫ v := componentFamilyMap_comp T.tame T.fine T.point hs g
  have hm : A.map k.op (componentUniversalMark T) =
      changeMark (SpecialLinearGroup.toGL g) (componentUniversalMark T) := by
    change A.map k.op (A.map (J T).op (universalMark K M T.tame T.fine)) = _
    rw [← Functor.map_comp_apply, ← op_comp, he, op_comp, Functor.map_comp_apply]
    change A.map (J T).op (A.map v.op (universalMark K M T.tame T.fine)) = _
    rw [show A.map v.op (universalMark K M T.tame T.fine) =
      changeMark (SpecialLinearGroup.toGL g) (universalMark K M T.tame T.fine) from
        familyMap_mark T.tame T.fine _]
    exact (changeMark_map (J T) _ _).symm
  apply eq_componentClassifyFamily_of_mark T _ hβ
  rw [op_comp, Functor.map_comp_apply]
  change A.map (componentClassifyFamily T α hα).op (A.map k.op (componentUniversalMark T)) = _
  rw [hm, ← changeMark_map, componentClassifyFamily_mark]

/-- The coarse point of a fine auxiliary lift on this component. -/
def tameCoarseOfLift {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    S (K := K) ⟶ tameCoarse T hs hNM :=
  componentSection T α hα ≫ tameCoarseπ T hs hNM

omit [NeZero N] [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] theorem tameCoarseOfLift_base {E : EllipticCurveGeom (S (K := K))} (α : Marks E M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    tameCoarseOfLift T hs hNM α hα ≫ tameCoarseBase T hs hNM = 𝟙 _ := by
  rw [tameCoarseOfLift, Category.assoc, tameCoarseπ_base, componentSection_base]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
include h4M in
/-- Equality in the actual invariant scheme quotient is precisely isomorphism of the
low-level elliptic objects, with their retained full basis. -/
theorem tameCoarseOfLift_eq_iff {E F : EllipticCurveGeom (S (K := K))}
    (α : Marks E M) (β : Marks F M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point)
    (hβ : classifyFullLevel β (closedPoint K) ∈ connectedComponent T.point) :
    tameCoarseOfLift T hs hNM α hα = tameCoarseOfLift T hs hNM β hβ ↔
      ∃ s : overField E ⟶ overField F, s.base = 𝟙 _ ∧
        (gamma (S (K := K)) N).map s.op (restrictMark T hNM hN β) = restrictMark T hNM hN α := by
  let a := componentSection T α hα
  let b := componentSection T β hβ
  let r := restrictLevel hNM hN T.tame
  have hpoint (g : smallKernel hNM) :
      a ≫ (smallSchemeAction T hs hNM g).asIso.hom = b ↔
        classifyFullLevel (changeMark (SpecialLinearGroup.toGL g.val⁻¹) α) = classifyFullLevel β := by
    have hc : (smallSchemeAction T hs hNM g).asIso.hom ≫ T.inclusion =
        T.inclusion ≫ (schemeIso T.tame T.fine (SpecialLinearGroup.toGL g.val⁻¹)).hom :=
      componentMap_over T.tame T.fine T.point hs g.val⁻¹
    have hd : (a ≫ (smallSchemeAction T hs hNM g).asIso.hom) ≫ T.inclusion =
        classifyFullLevel (changeMark (SpecialLinearGroup.toGL g.val⁻¹) α) := by
      rw [Category.assoc, hc, ← Category.assoc, componentSection_inclusion]
      exact (classify_changeMark T.tame T.fine _ α).symm
    rw [← hd, ← componentSection_inclusion T β hβ]
    exact (cancel_mono T.inclusion).symm
  change a ≫ affineSchemeQuotientπ _ = b ≫ affineSchemeQuotientπ _ ↔ _
  rw [affineSchemeQuotientπ_geometric_fibre (smallSchemeAction T hs hNM) a b]
  constructor
  · rintro ⟨g, hg⟩
    have h := (hpoint g).mp hg
    have h' := h.trans (Category.id_comp _).symm
    obtain ⟨s, hs', hmark⟩ := (classifyFullLevel_eq_iff T.tame T.fine rfl rfl
      (changeMark (SpecialLinearGroup.toGL g.val⁻¹) α) β (𝟙 _)).mp h'
    have hred : reduceGL hNM (SpecialLinearGroup.toGL g.val⁻¹) = 1 := by
      have hk : SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g.val = 1 :=
        g.property
      rw [← SpecialLinearGroup.toGL_map, map_inv, hk, inv_one, map_one]
    refine ⟨s, hs', ?_⟩
    change (gamma (S (K := K)) N).map s.op (r.app _ β) = r.app _ α
    rw [← restrictLevel_map hNM hN T.tame s β, hmark, restrictLevel_changeMark, hred, changeMark_one]
  · rintro ⟨s, hs', hmark⟩
    let D := gamma (S (K := K)) N
    obtain ⟨g, s', hker, hs'', _, hhigh⟩ :=
      (low_iso_iff_decorated_orbit (p := p) hNM hN T.tame h4M T.point α β hα hβ D
        (r.app _ α) (r.app _ β)).mp ⟨s, hs', hmark, hmark⟩
    have hg : g ∈ smallKernel hNM := hker
    let g' : smallKernel hNM := ⟨g, hg⟩
    refine ⟨g'⁻¹, (hpoint g'⁻¹).mpr ?_⟩
    have hval : (g'⁻¹ : smallKernel hNM).val⁻¹ = g := inv_inv g
    rw [hval]
    exact ((classifyFullLevel_eq_iff T.tame T.fine rfl rfl
      (changeMark (SpecialLinearGroup.toGL g) α) β (𝟙 _)).mpr ⟨s', hs'', hhigh⟩).trans
        (Category.id_comp _)

variable (hsmall : N = 1 ∨ N = 2)

include h4M hsmall in
private theorem exists_lift (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    ∃ α : Marks E M, restrictMark T hNM hN α = β ∧
      classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point :=
  small_level_lift_in_component (p := p) hNM hN T.tame h4M hsmall T.point E β

/-- The classifying map for an elliptic curve over the algebraically closed base field and
its full marking at the retained level one or two. -/
def tameCoarseClassify (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    S (K := K) ⟶ tameCoarse T hs hNM :=
  let α := (exists_lift T hNM hN h4M hsmall E β).choose
  tameCoarseOfLift T hs hNM α (exists_lift T hNM hN h4M hsmall E β).choose_spec.2

@[reassoc] theorem tameCoarseClassify_base (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    tameCoarseClassify T hs hNM hN h4M hsmall E β ≫ tameCoarseBase T hs hNM = 𝟙 _ :=
  tameCoarseOfLift_base T hs hNM _ _

set_option backward.isDefEq.respectTransparency false in
/-- The classifying maps agree exactly on isomorphic small-level objects. -/
theorem tameCoarseClassify_eq_iff {E F : EllipticCurveGeom (S (K := K))}
    (α : Marks E N) (β : Marks F N) :
    tameCoarseClassify T hs hNM hN h4M hsmall E α =
      tameCoarseClassify T hs hNM hN h4M hsmall F β ↔
      ∃ s : overField E ⟶ overField F, s.base = 𝟙 _ ∧
        (gamma (S (K := K)) N).map s.op β = α := by
  let e := exists_lift T hNM hN h4M hsmall E α
  let f := exists_lift T hNM hN h4M hsmall F β
  change tameCoarseOfLift T hs hNM e.choose e.choose_spec.2 =
    tameCoarseOfLift T hs hNM f.choose f.choose_spec.2 ↔ _
  rw [tameCoarseOfLift_eq_iff T hs hNM hN h4M, e.choose_spec.1, f.choose_spec.1]

set_option backward.isDefEq.respectTransparency false in
/-- Projecting a chosen fine lift gives the classifying map of its retained marking. -/
theorem tameCoarseClassify_restrict {E : EllipticCurveGeom (S (K := K))}
    (α : Marks E M) (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point) :
    tameCoarseClassify T hs hNM hN h4M hsmall E (restrictMark T hNM hN α) =
      tameCoarseOfLift T hs hNM α hα := by
  let e := exists_lift T hNM hN h4M hsmall E (restrictMark T hNM hN α)
  change tameCoarseOfLift T hs hNM e.choose e.choose_spec.2 = _
  apply (tameCoarseOfLift_eq_iff T hs hNM hN h4M _ _ _ _).mpr
  refine ⟨𝟙 _, EllObj.id_base _, ?_⟩
  rw [e.choose_spec.1, op_id, Functor.map_id_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Every ground-field point of the actual invariant scheme is represented by a low-level
marked elliptic curve. -/
theorem tameCoarseClassify_surjective (z : S (K := K) ⟶ tameCoarse T hs hNM)
    (hz : z ≫ tameCoarseBase T hs hNM = 𝟙 _) :
    ∃ (E : EllipticCurveGeom (S (K := K))) (α : Marks E N),
      tameCoarseClassify T hs hNM hN h4M hsmall E α = z := by
  let π := tameCoarseπ T hs hNM
  have : IsFinite π := tameCoarseπ_finite T hs hNM
  obtain ⟨y, hy⟩ := (π.exists_comp_eq_iff_mem_range z).mpr (π.surjective _)
  have hybase : y ≫ T.baseMap = 𝟙 _ := by
    rw [← tameCoarseπ_base T hs hNM, ← Category.assoc, hy, hz]
  let m : fullLevelScheme K M ⟶ S (K := K) := (fullLevelSchemeOver K M T.tame T.fine).hom
  have hm : (y ≫ T.inclusion) ≫ m = 𝟙 _ := (Category.assoc _ _ _).trans hybase
  obtain ⟨E, α, hα⟩ := classifyFullLevel_surjective T.tame T.fine (y ≫ T.inclusion) hm
  have hαp : classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point := by
    rw [hα, Scheme.Hom.comp_apply, ← componentOpen_coe K M T.tame T.fine T.point]
    exact (y (closedPoint K)).property
  have he : componentSection T α hαp = y :=
    (cancel_mono T.inclusion).mp ((componentSection_inclusion T α hαp).trans hα)
  refine ⟨E, restrictMark T hNM hN α, ?_⟩
  rw [tameCoarseClassify_restrict T hs hNM hN h4M hsmall α hαp, tameCoarseOfLift, he]
  exact hy

#print axioms tameCoarseπ_finite
#print axioms tameCoarseOfLift_eq_iff
#print axioms tameCoarseClassify_eq_iff
#print axioms tameCoarseClassify_surjective
#print axioms componentClassifyFamily_changeMark

end
end IgusaAuxiliaryModuli
