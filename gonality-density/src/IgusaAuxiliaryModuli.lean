import IgusaTameForgetOne
import IgusaTameActionComponent
import TauCeti.Data.ZMod.MulCastHom

/-! # Forgetting an auxiliary fine tame level -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaTameAction MonoidalCategory MonObj
open scoped MatrixGroups

namespace IgusaAuxiliaryModuli

noncomputable section

universe u

variable {K : Type u} [Field K] {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)

private abbrev Base (K : Type u) [Field K] := Spec (.of K)

private abbrev P (K : Type u) [Field K] (d : ℕ) [NeZero d] :=
  gamma (Base K) d

private theorem residue_ne {d : ℕ} (hd : (d : K) ≠ 0) (x : Base K) :
    (d : (Base K).residueField x) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff x).mpr hd

private abbrev scale : ZMod N →+ ZMod M :=
  ZMod.mulCastHom (M / N) (Nat.mul_div_cancel' hNM)

omit [NeZero N] in
private theorem scale_injective : Function.Injective (scale hNM) :=
  ZMod.mulCastHom_injective _ _ (by
    intro hz
    have := Nat.mul_div_cancel' hNM
    rw [hz, Nat.mul_zero] at this
    exact NeZero.ne M this.symm)

/-- The inclusion of the standard (N)-torsion in the standard (M)-torsion. -/
def torsionInclusion :
    Multiplicative (ZMod N × ZMod N) →* Multiplicative (ZMod M × ZMod M) :=
  AddMonoidHom.toMultiplicative ((scale hNM).prodMap (scale hNM))

omit [NeZero N] in
/-- The standard inclusion is injective. -/
theorem torsionInclusion_injective : Function.Injective (torsionInclusion hNM) := by
  intro x y he
  apply Multiplicative.toAdd.injective
  have he' : ((scale hNM) x.toAdd.1, (scale hNM) x.toAdd.2) =
      ((scale hNM) y.toAdd.1, (scale hNM) y.toAdd.2) := congrArg Multiplicative.toAdd he
  exact Prod.ext (scale_injective hNM (congrArg Prod.fst he'))
    (scale_injective hNM (congrArg Prod.snd he'))

/-- Restrict a full Drinfeld level structure along the standard inclusion of torsion labels. -/
def restrictLevel : P K M ⟶ P K N :=
  gammaToGammaNaive (Base K) M (residue_ne hM) ≫
    naiveLevelMap (Base K) (torsionInclusion hNM) (torsionInclusion_injective hNM) ≫
    (gammaIsoGammaNaive (Base K) N (residue_ne hN)).inv

@[simp] theorem gammaEquiv_restrictLevel {X : EllObj (Base K)} (α : (P K M).obj (op X)) :
    (gammaEquiv X ((restrictLevel hNM hN hM).app (op X) α)).val =
      (gammaEquiv X α).val.comp (torsionInclusion hNM) := by
  let e := gammaIsoGammaNaive (Base K) N (residue_ne hN)
  let m := (gammaToGammaNaive (Base K) M (residue_ne hM)).app (op X) α
  let a := (naiveLevelMap (Base K) (torsionInclusion hNM)
    (torsionInclusion_injective hNM)).app (op X) m
  have ha : e.hom.app (op X) (e.inv.app (op X) a) = a := by
    exact ConcreteCategory.congr_hom (e.app (op X)).inv_hom_id a
  change (gammaEquiv X (e.inv.app (op X) a)).val = _
  rw [← naiveLevelEquiv_gammaToGammaNaive_app (hN := residue_ne hN)]
  change (naiveLevelEquiv X (e.hom.app (op X) (e.inv.app (op X) a))).val = _
  rw [ha]
  simp only [a, m, naiveLevelEquiv_naiveLevelMap_app, naiveLevelEquiv_gammaToGammaNaive_app]

/-- Tame level restriction is natural under pointed cartesian morphisms of elliptic families. -/
theorem restrictLevel_map {X Y : EllObj (Base K)} (f : X ⟶ Y)
    (β : (P K M).obj (op Y)) :
    (restrictLevel hNM hN hM).app (op X) ((P K M).map f.op β) =
      (P K N).map f.op ((restrictLevel hNM hN hM).app (op Y) β) := by
  let r : P K M ⟶ P K N := restrictLevel hNM hN hM
  change r.app (op X) ((P K M).map f.op β) = (P K N).map f.op (r.app (op Y) β)
  have he := NatTrans.naturality_apply r f.op β
  rw [← he]

/-- The basis-change matrix reduced entry by entry modulo the retained level. -/
abbrev reduceGL : GL (Fin 2) (ZMod M) →* GL (Fin 2) (ZMod N) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom hNM (ZMod N))

omit [NeZero N] [NeZero M] in
/-- The inclusion of torsion labels intertwines the original matrix with its reduction. -/
theorem torsionInclusion_intertwine (g : GL (Fin 2) (ZMod M))
    (v : Multiplicative (ZMod N × ZMod N)) :
    torsionInclusion hNM (zmodProdMulAutEquiv N (reduceGL hNM g) v) =
      zmodProdMulAutEquiv M g (torsionInclusion hNM v) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  have hm (r : ZMod M) (z : ZMod N) :
      scale hNM (ZMod.castHom hNM (ZMod N) r * z) = r * scale hNM z :=
    ZMod.mulCastHom_castHom_mul (M / N) (Nat.mul_div_cancel' hNM) r z
  rw [zmodProdMulAutEquiv_apply]
  change Multiplicative.ofAdd
      (scale hNM (reduceGL hNM g 0 0 * a + reduceGL hNM g 0 1 * b),
        scale hNM (reduceGL hNM g 1 0 * a + reduceGL hNM g 1 1 * b)) =
    zmodProdMulAutEquiv M g (Multiplicative.ofAdd (scale hNM a, scale hNM b))
  simp only [zmodProdMulAutEquiv_apply, Matrix.GeneralLinearGroup.map_apply, map_add, hm]

/-- Restricting the marking commutes with the corresponding change of basis. -/
theorem restrictLevel_changeMark {X : EllObj (Base K)} (g : GL (Fin 2) (ZMod M))
    (α : (P K M).obj (op X)) :
    (restrictLevel hNM hN hM).app _ (changeMark g α) =
      changeMark (reduceGL hNM g) ((restrictLevel hNM hN hM).app _ α) := by
  apply (gammaEquiv X).injective
  apply Subtype.ext
  simp only [gammaEquiv_restrictLevel, changeMark, gammaEquiv_gammaAction_hom_app]
  apply MonoidHom.ext
  intro v
  change (gammaEquiv X α).val (zmodProdMulAutEquiv M g (torsionInclusion hNM v)) =
    (gammaEquiv X α).val (torsionInclusion hNM (zmodProdMulAutEquiv N (reduceGL hNM g) v))
  rw [torsionInclusion_intertwine]

variable (h3N : 3 ≤ N) (h3M : 3 ≤ M)

private abbrev R (d : ℕ) [NeZero d] (hd : (d : K) ≠ 0) (h3d : 3 ≤ d) :=
  universalRepresentableBy K d hd h3d

/-- The pointed cartesian morphism of universal elliptic families forgetting level. -/
def forgetFamily : universalFamily K M hM h3M ⟶ universalFamily K N hN h3N :=
  IgusaTameForgetOne.forgetFamilyHom (R M hM h3M) (R N hN h3N) (restrictLevel hNM hN hM)

/-- The forgetful morphism between the actual two fine level schemes. -/
abbrev forgetLevel : fullLevelScheme K M ⟶ fullLevelScheme K N :=
  (forgetFamily hNM hN hM h3N h3M).base

/-- The forgetful map of fine level is finite étale. -/
theorem finiteEtale_forgetLevel :
    IsFinite (forgetLevel hNM hN hM h3N h3M) ∧ Etale (forgetLevel hNM hN hM h3N h3M) :=
  IgusaTameForgetOne.finiteEtale_forgetFamilyHom (R M hM h3M) (R N hN h3N)
    (restrictLevel hNM hN hM) (gammaRelRepData (Base K) M) (gammaRelRepData (Base K) N)
    (hasProperty_isFinite_gammaRelRepData _ _) (hasProperty_etale_gammaRelRepData _ _ (residue_ne hM))
    (hasProperty_isFinite_gammaRelRepData _ _) (hasProperty_etale_gammaRelRepData _ _ (residue_ne hN))

private theorem representation_universal {d : ℕ} [NeZero d] (hd : (d : K) ≠ 0)
    (h3d : 3 ≤ d) : (R d hd h3d).homEquiv (𝟙 _) = universalMark K d hd h3d := by
  let F := fineFullLevel K d hd h3d
  let k := F.1.baseChangeFunctorHom (Over.mk (fineBaseIso K d hd h3d).inv)
  change F.2.homEquiv (𝟙 _ ≫ k) = (P K d).map k.op (F.2.homEquiv (𝟙 _))
  rw [Category.id_comp, F.2.homEquiv_eq]

private theorem representation_mark {d : ℕ} [NeZero d] (hd : (d : K) ≠ 0)
    (h3d : 3 ≤ d) {X : EllObj (Base K)} (f : X ⟶ universalFamily K d hd h3d) :
    (R d hd h3d).homEquiv f = (P K d).map f.op (universalMark K d hd h3d) := by
  rw [← representation_universal hd h3d]
  exact (R d hd h3d).homEquiv_eq f

private theorem classify_representation {d : ℕ} [NeZero d] (hd : (d : K) ≠ 0)
    (h3d : 3 ≤ d) {X : EllObj (Base K)} (f : X ⟶ universalFamily K d hd h3d) :
    classifyFullLevel ((R d hd h3d).homEquiv f) = f.base := by
  rw [(R d hd h3d).homEquiv_eq, representation_universal, classifyFullLevel_map,
    classify_universalMark]
  exact Category.comp_id _

/-- Pulling back the smaller level's universal marking gives the restricted full marking. -/
theorem forgetFamily_mark :
    (P K N).map (forgetFamily hNM hN hM h3N h3M).op (universalMark K N hN h3N) =
      (restrictLevel hNM hN hM).app _ (universalMark K M hM h3M) := by
  rw [← representation_universal hN h3N, ← representation_universal hM h3M,
    ← (R N hN h3N).homEquiv_eq]
  exact (R N hN h3N).homEquiv.apply_symm_apply _

private theorem forgetFamily_homEquiv {X : EllObj (Base K)}
    (f : X ⟶ universalFamily K M hM h3M) :
    (R N hN h3N).homEquiv (f ≫ forgetFamily hNM hN hM h3N h3M) =
      (restrictLevel hNM hN hM).app _ ((R M hM h3M).homEquiv f) := by
  rw [representation_mark hN h3N, representation_mark hM h3M, op_comp, Functor.map_comp_apply]
  change (P K N).map f.op ((P K N).map (forgetFamily hNM hN hM h3N h3M).op
    (universalMark K N hN h3N)) = _
  rw [forgetFamily_mark]
  have hnat := NatTrans.naturality_apply (restrictLevel hNM hN hM) f.op
    (universalMark K M hM h3M)
  rw [← hnat]

/-- Classifying and then forgetting gives the classifying map of the restricted marking. -/
@[reassoc] theorem classify_forgetLevel {X : EllObj (Base K)} (α : (P K M).obj (op X)) :
    classifyFullLevel α ≫ forgetLevel hNM hN hM h3N h3M =
      classifyFullLevel ((restrictLevel hNM hN hM).app _ α) := by
  let f := (R M hM h3M).homEquiv.symm α
  have hf : (R M hM h3M).homEquiv f = α := (R M hM h3M).homEquiv.apply_symm_apply _
  have hb : classifyFullLevel α = f.base := hf ▸ classify_representation hM h3M f
  have hfg := forgetFamily_homEquiv hNM hN hM h3N h3M f
  rw [hf] at hfg
  rw [hb, ← hfg, classify_representation, EllObj.comp_base]
  rfl

/-- A point in a fine forgetful fibre comes from a full higher marking on the
particular elliptic family with the specified lower marking. -/
theorem exists_mark_of_forgetLevel_fibre {X : EllObj (Base K)} (β : (P K N).obj (op X))
    (z : X.base ⟶ fullLevelScheme K M)
    (hz : z ≫ forgetLevel hNM hN hM h3N h3M = classifyFullLevel β) :
    ∃ α : (P K M).obj (op X), classifyFullLevel α = z ∧
      (restrictLevel hNM hN hM).app _ α = β := by
  let k := (R N hN h3N).homEquiv.symm β
  have hk : (R N hN h3N).homEquiv k = β := (R N hN h3N).homEquiv.apply_symm_apply _
  have hb : classifyFullLevel β = k.base := hk ▸ classify_representation hN h3N k
  let f := forgetFamily hNM hN hM h3N h3M
  let g := EllObj.Hom.lift f k z (hz.trans hb)
  refine ⟨(R M hM h3M).homEquiv g, classify_representation hM h3M g, ?_⟩
  have hg : g ≫ f = k := EllObj.Hom.lift_comp _ _ _ _
  exact (forgetFamily_homEquiv hNM hN hM h3N h3M g).symm.trans
    ((congrArg (R N hN h3N).homEquiv hg).trans hk)

/-- Changing the higher marking and forgetting commutes with changing the lower marking
by the reduced matrix, as an identity on the universal elliptic families. -/
theorem forgetFamily_equivariant (g : GL (Fin 2) (ZMod M)) :
    familyMap hM h3M g ≫ forgetFamily hNM hN hM h3N h3M =
      forgetFamily hNM hN hM h3N h3M ≫ familyMap hN h3N (reduceGL hNM g) := by
  apply (R N hN h3N).homEquiv.injective
  simp only [representation_mark, op_comp, Functor.map_comp_apply, forgetFamily_mark,
    familyMap_mark, ← changeMark_map]
  rw [← NatTrans.naturality_apply (restrictLevel hNM hN hM) (familyMap hM h3M g).op,
    familyMap_mark, restrictLevel_changeMark]

/-- The actual fine forgetful map is equivariant under basis change and reduction. -/
@[reassoc] theorem forgetLevel_equivariant (g : GL (Fin 2) (ZMod M)) :
    (schemeIso hM h3M g).hom ≫ forgetLevel hNM hN hM h3N h3M =
      forgetLevel hNM hN hM h3N h3M ≫ (schemeIso hN h3N (reduceGL hNM g)).hom :=
  congrArg EllObj.Hom.base (forgetFamily_equivariant hNM hN hM h3N h3M g)

/-- The actual target point on the lower full-level curve. -/
abbrev reducedPoint (x : fullLevelScheme K M) : fullLevelScheme K N :=
  forgetLevel hNM hN hM h3N h3M x

variable (x : fullLevelScheme K M)

local notation "y" => reducedPoint hNM hN hM h3N h3M x
local notation "iM" => componentInclusion K M hM h3M x
local notation "iN" => componentInclusion K N hN h3N y

/-- The morphism from the connected component through the higher marking to the
connected component through its restriction. -/
def forgetComponent : component K M hM h3M x ⟶ component K N hN h3N y :=
  IsOpenImmersion.lift iN (iM ≫ forgetLevel hNM hN hM h3N h3M) (by
    rintro _ ⟨z, rfl⟩
    have hz : iM z ∈ connectedComponent x := by
      rw [← componentOpen_coe K M hM h3M x]
      exact z.property
    have hy : forgetLevel hNM hN hM h3N h3M (iM z) ∈ connectedComponent y :=
      (forgetLevel hNM hN hM h3N h3M).continuous.mapsTo_connectedComponent x hz
    rw [← componentOpen_coe K N hN h3N y] at hy
    exact ⟨⟨_, hy⟩, rfl⟩)

@[reassoc] theorem forgetComponent_over :
    forgetComponent hNM hN hM h3N h3M x ≫ iN = iM ≫ forgetLevel hNM hN hM h3N h3M :=
  IsOpenImmersion.lift_fac _ _ _

/-- The morphism of connected modular components is finite étale. -/
theorem finiteEtale_forgetComponent :
    IsFinite (forgetComponent hNM hN hM h3N h3M x) ∧
      Etale (forgetComponent hNM hN hM h3N h3M x) := by
  let f := forgetLevel hNM hN hM h3N h3M
  let g := forgetComponent hNM hN hM h3N h3M x
  have ⟨_, _⟩ := finiteEtale_forgetLevel hNM hN hM h3N h3M
  have : IsClosedImmersion iM := by
    apply IsClosedImmersion.of_isPreimmersion
    change IsClosed (Set.range (componentOpen K M hM h3M x).ι)
    rw [Scheme.Opens.range_ι, componentOpen_coe]
    exact isClosed_connectedComponent
  have h : g ≫ iN = iM ≫ f := forgetComponent_over hNM hN hM h3N h3M x
  have : IsFinite (g ≫ iN) := h ▸ (inferInstance : IsFinite (iM ≫ f))
  have : Etale (g ≫ iN) := h ▸ (inferInstance : Etale (iM ≫ f))
  exact ⟨IsFinite.of_comp g iN, Etale.of_comp g iN⟩

/-- The forgetful morphism surjects onto the component through the restricted point. -/
theorem surjective_forgetComponent : Surjective (forgetComponent hNM hN hM h3N h3M x) := by
  let g := forgetComponent hNM hN hM h3N h3M x
  have ⟨_, _⟩ := finiteEtale_forgetComponent hNM hN hM h3N h3M x
  refine ⟨Set.range_eq_univ.mp ((IsClopen.eq_univ ?_) ?_)⟩
  · exact ⟨g.isClosedMap.isClosed_range, g.isOpenMap.isOpen_range⟩
  · exact Set.range_nonempty g

/-- The restriction between connected components is a cartesian morphism of pointed
elliptic families. -/
def forgetComponentFamily :
    componentFamily K M hM h3M x ⟶ componentFamily K N hN h3N y :=
  let jM := (universalFamily K M hM h3M).baseChangeFunctorHom (Over.mk iM)
  let jN := (universalFamily K N hN h3N).baseChangeFunctorHom (Over.mk iN)
  EllObj.Hom.lift jN (jM ≫ forgetFamily hNM hN hM h3N h3M)
    (forgetComponent hNM hN hM h3N h3M x) (forgetComponent_over hNM hN hM h3N h3M x)

@[simp] theorem forgetComponentFamily_base :
    (forgetComponentFamily hNM hN hM h3N h3M x).base =
      forgetComponent hNM hN hM h3N h3M x := rfl

@[reassoc] theorem forgetComponentFamily_comp :
    forgetComponentFamily hNM hN hM h3N h3M x ≫
      (universalFamily K N hN h3N).baseChangeFunctorHom (Over.mk iN) =
    (universalFamily K M hM h3M).baseChangeFunctorHom (Over.mk iM) ≫
      forgetFamily hNM hN hM h3N h3M :=
  EllObj.Hom.lift_comp _ _ _ _

#print axioms gammaEquiv_restrictLevel
#print axioms finiteEtale_forgetLevel
#print axioms classify_forgetLevel
#print axioms exists_mark_of_forgetLevel_fibre
#print axioms forgetLevel_equivariant
#print axioms forgetFamily_equivariant
#print axioms finiteEtale_forgetComponent
#print axioms surjective_forgetComponent
#print axioms forgetComponentFamily_comp

end
end IgusaAuxiliaryModuli
