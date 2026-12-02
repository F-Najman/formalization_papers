import IgusaAuxiliaryCommonMark
import IgusaAuxiliaryOrdinaryTransport
import IgusaAuxiliaryFixedFieldTheorem75

/-! Changing fine components by a diagonal matrix preserves low-level quotients. -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaAuxiliaryModuli IgusaAuxiliaryOrdinary IgusaTameAction IgusaTameComponents Matrix
open scoped MatrixGroups IntermediateField

namespace IgusaAuxiliaryCommon

noncomputable section

variable {N M : ℕ}

private def conjugateSL (d : GL (Fin 2) (ZMod M)) (a : SL(2, ZMod M)) : SL(2, ZMod M) :=
  SpecialLinearGroup.toGLKerEquiv.symm
    ⟨d⁻¹ * SpecialLinearGroup.toGL a * d, by
      change GeneralLinearGroup.det (d⁻¹ * SpecialLinearGroup.toGL a * d) = 1
      simp [SpecialLinearGroup.coeToGL_det]⟩

private theorem toGL_conjugateSL (d : GL (Fin 2) (ZMod M)) (a : SL(2, ZMod M)) :
    SpecialLinearGroup.toGL (conjugateSL d a) = d⁻¹ * SpecialLinearGroup.toGL a * d := by
  let z : (GeneralLinearGroup.det : GL (Fin 2) (ZMod M) →* _).ker :=
    ⟨d⁻¹ * SpecialLinearGroup.toGL a * d, by
      change GeneralLinearGroup.det (d⁻¹ * SpecialLinearGroup.toGL a * d) = 1
      simp [SpecialLinearGroup.coeToGL_det]⟩
  exact congrArg Subtype.val (SpecialLinearGroup.toGLKerEquiv.apply_symm_apply z)

private theorem conjugateSL_inverse (d : GL (Fin 2) (ZMod M)) (a : SL(2, ZMod M)) :
    conjugateSL d⁻¹ (conjugateSL d a) = a := by
  apply SpecialLinearGroup.toGL_injective
  simp only [toGL_conjugateSL, inv_inv]
  group

/-- On the full fine group, a change of component conjugates the marking factor and
preserves the Igusa unit factor. -/
def conjugateLevel (p e : ℕ) (d : GL (Fin 2) (ZMod M)) : LevelGroup p e M ≃ LevelGroup p e M :=
  (Equiv.refl _).prodCongr
    ⟨conjugateSL d, conjugateSL d⁻¹,
      conjugateSL_inverse d, fun a ↦ by simpa only [inv_inv] using conjugateSL_inverse d⁻¹ a⟩

theorem tameReduction_conjugateLevel (p e : ℕ) (hNM : N ∣ M)
    (d : GL (Fin 2) (ZMod M)) (hd : reduceGL hNM d = 1) (g : LevelGroup p e M) :
    tameReduction p e hNM (conjugateLevel p e d g) = tameReduction p e hNM g := by
  apply Prod.ext
  · rfl
  change SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) (conjugateSL d g.2) =
    SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g.2
  apply SpecialLinearGroup.toGL_injective
  rw [← reduceGL_toGL, ← reduceGL_toGL, toGL_conjugateSL, map_mul, map_mul, map_inv, hd]
  simp

private def fixedFieldTransport {K L L' G : Type*} [Field K] [Field L] [Field L']
    [Algebra K L] [Algebra K L'] [Group G]
    (ρ : G →* (L ≃ₐ[K] L)) (τ : G →* (L' ≃ₐ[K] L'))
    (j : L' ≃ₐ[K] L) (c : G ≃ G) (C : Subgroup G)
    (hC : ∀ g, c g ∈ C ↔ g ∈ C) (h : ∀ g x, ρ g (j x) = j (τ (c g) x)) :
    IntermediateField.fixedField (C.map τ) ≃ₐ[K] IntermediateField.fixedField (C.map ρ) := by
  refine ((IntermediateField.fixedField (C.map τ)).equivMap j.toAlgHom).trans
    (IntermediateField.equivOfEq ?_)
  ext x
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [IntermediateField.mem_fixedField_iff] at hy ⊢
    rintro _ ⟨g, hg, rfl⟩
    change ρ g (j y) = j y
    rw [h, hy _ ⟨c g, (hC g).2 hg, rfl⟩]
  · intro hx
    obtain ⟨y, rfl⟩ := j.surjective x
    refine ⟨y, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, rfl⟩ := c.surjective g
    apply j.injective
    exact (h a y).symm.trans (hx _ ⟨a, (hC a).1 hg, rfl⟩)

section Geometry

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] [NeZero M]
    (T U : Mark K p M) (d : GL (Fin 2) (ZMod M))

private abbrev ambientChange (T : Mark K p M) (d : GL (Fin 2) (ZMod M)) :=
  (schemeIso T.tame T.fine d).hom

private abbrev entersComponent := ambientChange T d T.point ∈ connectedComponent U.point

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem component_range_eq (hd : entersComponent T U d) :
    Set.range (T.inclusion ≫ ambientChange T d) = Set.range U.inclusion := by
  have ht : Set.range T.inclusion = connectedComponent T.point := by
    change Set.range (componentOpen K M T.tame T.fine T.point).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe]
  have hu : Set.range U.inclusion = connectedComponent U.point := by
    change Set.range (componentOpen K M U.tame U.fine U.point).ι = _
    rw [Scheme.Opens.range_ι, componentOpen_coe]
  calc
    Set.range (T.inclusion ≫ ambientChange T d) = ambientChange T d '' Set.range T.inclusion := by
      rw [← Set.range_comp]
      rfl
    _ = connectedComponent (ambientChange T d T.point) := by
      rw [ht]
      exact (ambientChange T d).homeomorph.image_connectedComponent T.point
    _ = Set.range U.inclusion := by rw [hu, connectedComponent_eq hd]

/-- Restrict a change of tame marking to the two connected components it identifies. -/
def componentChangeIso (hd : entersComponent T U d) : T.base ≅ U.base :=
  IsOpenImmersion.isoOfRangeEq (T.inclusion ≫ ambientChange T d) U.inclusion (component_range_eq T U d hd)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] theorem componentChangeIso_over (hd : entersComponent T U d) :
    (componentChangeIso T U d hd).hom ≫ U.inclusion = T.inclusion ≫ ambientChange T d :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private abbrev familyInclusion (V : Mark K p M) :=
  (universalFamily K M V.tame V.fine).baseChangeFunctorHom (Over.mk V.inclusion)

/-- The marked elliptic families are identified by the same change of basis. -/
def changeFamily (hd : entersComponent T U d) : markedFamily T ⟶ markedFamily U :=
  EllObj.Hom.lift (familyInclusion U) (familyInclusion T ≫ familyMap T.tame T.fine d)
    (componentChangeIso T U d hd).hom (componentChangeIso_over T U d hd)

variable (hd : entersComponent T U d)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[simp] theorem changeFamily_base :
    (changeFamily T U d hd).base = (componentChangeIso T U d hd).hom := rfl

instance : IsIso (tameProjection T U (changeFamily T U d hd)) :=
  inferInstanceAs (IsIso (componentChangeIso T U d hd).hom)

instance (n : ℕ) : IsIso (positiveProjection T U (changeFamily T U d hd) n) :=
  (positiveProjection_isPullback T U (changeFamily T U d hd) n).isIso_fst_of_isIso

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
@[reassoc] private theorem changeFamily_comp :
    changeFamily T U d hd ≫ familyInclusion U =
      familyInclusion T ≫ familyMap T.tame T.fine d :=
  EllObj.Hom.lift_comp _ _ _ _

omit [NeZero M] in
private theorem conj_matrix (b : SL(2, ZMod M)) :
    SpecialLinearGroup.toGL b * d = d * SpecialLinearGroup.toGL (conjugateSL d b) := by
  rw [toGL_conjugateSL]
  group

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- Changing the ambient tame marking intertwines the fine actions by conjugation. -/
theorem changeFamily_conj (b : SL(2, ZMod M)) (hs : T.Stable) (ht : U.Stable) :
    componentFamilyMap T.tame T.fine T.point hs b ≫ changeFamily T U d hd =
      changeFamily T U d hd ≫ componentFamilyMap U.tame U.fine U.point ht (conjugateSL d b) := by
  have hc : ∀ {V : EllObj (Spec (.of K))} (f g : V ⟶ markedFamily U),
      f ≫ familyInclusion U = g ≫ familyInclusion U → f = g := by
    intro V f g h
    have hh := congrArg EllObj.Hom.base h
    rw [EllObj.comp_base, EllObj.comp_base, EllObj.baseChangeFunctorHom_base] at hh
    have hb := (cancel_mono U.inclusion).mp hh
    exact (EllObj.Hom.eq_lift _ _ _ rfl _ h hb).trans
      (EllObj.Hom.eq_lift _ _ _ rfl _ rfl rfl).symm
  apply hc
  let A := componentFamilyMap T.tame T.fine T.point hs b
  let B := componentFamilyMap U.tame U.fine U.point ht (conjugateSL d b)
  let f := changeFamily T U d hd
  change (A ≫ f) ≫ familyInclusion U = (f ≫ B) ≫ familyInclusion U
  have ha : A ≫ familyInclusion T =
      familyInclusion T ≫ familyMap T.tame T.fine (SpecialLinearGroup.toGL b) :=
    componentFamilyMap_comp T.tame T.fine T.point hs b
  have hb : B ≫ familyInclusion U =
      familyInclusion U ≫ familyMap T.tame T.fine (SpecialLinearGroup.toGL (conjugateSL d b)) :=
    componentFamilyMap_comp U.tame U.fine U.point ht _
  have hf : f ≫ familyInclusion U = familyInclusion T ≫ familyMap T.tame T.fine d :=
    changeFamily_comp T U d hd
  rw [Category.assoc, hf, ← Category.assoc, ha, Category.assoc,
    Category.assoc f, hb, ← Category.assoc f, hf, Category.assoc]
  rw [← familyMap_mul, ← familyMap_mul, conj_matrix]

/-- Pullback on tame function fields along a change of component. -/
def tameChangeFieldEquiv : U.base.functionField ≃ₐ[K] T.base.functionField where
  __ := (tameProjection T U (changeFamily T U d hd)).functionFieldEquiv
  commutes' := fun k ↦ (tameProjection T U (changeFamily T U d hd)).functionFieldMap_algebraMap K k

/-- Pullback on positive Igusa function fields along a change of component. -/
def positiveChangeFieldEquiv (n : ℕ) :
    (U.positive n).functionField ≃ₐ[K] (T.positive n).functionField where
  __ := (positiveProjection T U (changeFamily T U d hd) n).functionFieldEquiv
  commutes' := fun k ↦ (positiveProjection T U (changeFamily T U d hd) n).functionFieldMap_algebraMap K k

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- Pullback intertwines the tame field actions by conjugation. -/
theorem tameChangeFieldEquiv_conj (hs : T.Stable) (ht : U.Stable)
    (g : LevelGroup p 0 M) (x : U.base.functionField) :
    T.tameFieldAction hs g (tameChangeFieldEquiv T U d hd x) =
      tameChangeFieldEquiv T U d hd (U.tameFieldAction ht (conjugateLevel p 0 d g) x) := by
  let f := tameProjection T U (changeFamily T U d hd)
  let A := (componentIso T.tame T.fine T.point hs g.2).hom
  let B := (componentIso U.tame U.fine U.point ht (conjugateSL d g.2)).hom
  change A.functionFieldMap (f.functionFieldMap x) = f.functionFieldMap (B.functionFieldMap x)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    ← Scheme.Hom.functionFieldMap_comp]
  have h : A ≫ f = f ≫ B :=
    congrArg EllObj.Hom.base (changeFamily_conj T U d hd g.2 hs ht)
  simp only [h]

/-- Pullback intertwines the joint field actions by conjugation of the marking factor. -/
theorem positiveChangeFieldEquiv_conj (hs : T.Stable) (ht : U.Stable) (n : ℕ)
    (g : LevelGroup p (n+1) M) (x : (U.positive n).functionField) :
    T.jointFieldAction hs n g (positiveChangeFieldEquiv T U d hd n x) =
      positiveChangeFieldEquiv T U d hd n
        (U.jointFieldAction ht n (conjugateLevel p (n+1) d g) x) :=
  positiveProjection_jointFieldAction_of_family T U (changeFamily T U d hd) hs ht n
    g (conjugateLevel p (n+1) d g) rfl (changeFamily_conj T U d hd g.2 hs ht) x

variable (hNM : N ∣ M) (hred : reduceGL hNM d = 1)

/-- Two tame fixed fields pulled back from a small subgroup are identified by an
ambient matrix that reduces to the identity at the retained level. -/
def tameFixed_changeComponent (hs : T.Stable) (ht : U.Stable) (H : Subgroup (LevelGroup p 0 N)) :
    U.tameFixed ht (H.comap (tameReduction p 0 hNM)) ≃ₐ[K]
      T.tameFixed hs (H.comap (tameReduction p 0 hNM)) :=
  fixedFieldTransport (T.tameFieldAction hs) (U.tameFieldAction ht)
    (tameChangeFieldEquiv T U d hd) (conjugateLevel p 0 d) _
    (fun g ↦ by
      change tameReduction p 0 hNM (conjugateLevel p 0 d g) ∈ H ↔ tameReduction p 0 hNM g ∈ H
      rw [tameReduction_conjugateLevel p 0 hNM d hred])
    (tameChangeFieldEquiv_conj T U d hd hs ht)

/-- Two positive fixed fields pulled back from a small subgroup are identified by
the same ambient matrix. -/
def positiveFixed_changeComponent (hs : T.Stable) (ht : U.Stable) (n : ℕ)
    (H : Subgroup (LevelGroup p (n+1) N)) :
    U.jointFixed ht n (H.comap (tameReduction p (n+1) hNM)) ≃ₐ[K]
      T.jointFixed hs n (H.comap (tameReduction p (n+1) hNM)) :=
  fixedFieldTransport (T.jointFieldAction hs n) (U.jointFieldAction ht n)
    (positiveChangeFieldEquiv T U d hd n) (conjugateLevel p (n+1) d) _
    (fun g ↦ by
      change tameReduction p (n+1) hNM (conjugateLevel p (n+1) d g) ∈ H ↔
        tameReduction p (n+1) hNM g ∈ H
      rw [tameReduction_conjugateLevel p (n+1) hNM d hred])
    (positiveChangeFieldEquiv_conj T U d hd hs ht n)

end Geometry

#print axioms tameReduction_conjugateLevel
#print axioms changeFamily_conj
#print axioms tameChangeFieldEquiv_conj
#print axioms positiveChangeFieldEquiv_conj
#print axioms tameFixed_changeComponent
#print axioms positiveFixed_changeComponent

end

end IgusaAuxiliaryCommon
