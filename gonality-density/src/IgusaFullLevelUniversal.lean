import IgusaFullLevelUniversalFine

/-!
# The universal elliptic family on the full-level quotient

The classifying morphism of a representing family identifies its base with the
double quotient by an auxiliary rigidifier. The inverse transports the
representing family to the exact full-level scheme used for the supersingular count.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry

namespace IgusaFullLevelUniversal

noncomputable section

universe u

section Comparison

variable {B : Scheme.{u}} {P Q : ModuliProblem B} {U V : EllObj B}
  (D : Q.RelRepData) (R : (P ⊗ Q).RepresentableBy V) (RU : P.RepresentableBy U)

private abbrev mark : P.obj (op U) := RU.homEquiv (𝟙 U)

private def toFine : V ⟶ U :=
  RU.homEquiv.symm (R.homEquiv (𝟙 V)).1

private theorem toFine_homEquiv {W : EllObj B} (f : W ⟶ V) :
    RU.homEquiv (f ≫ toFine R RU) = (R.homEquiv f).1 := by
  have hf := R.homEquiv_comp f (𝟙 V)
  rw [Category.comp_id] at hf
  rw [RU.homEquiv_comp, toFine, Equiv.apply_symm_apply, hf]
  rfl

private theorem toFine_coequalizes :
    (D.rep V).hom ≫ (toFine R RU).base = (D.doubleSnd R).base ≫ (toFine R RU).base := by
  have h := D.fst_homEquiv_comp_doubleSnd R (𝟙 (V.baseChangeFunctor.obj (D.rep V)))
  rw [Category.id_comp, Category.id_comp] at h
  have hh : V.baseChangeFunctorHom (D.rep V) ≫ toFine R RU =
      D.doubleSnd R ≫ toFine R RU := RU.homEquiv.injective <| by
    rw [toFine_homEquiv, toFine_homEquiv, h]
  exact congrArg EllObj.Hom.base hh

variable (hf : D.HasProperty @Flat) (hl : D.HasProperty @LocallyOfFinitePresentation)
  (hs : D.HasProperty @Surjective)
  [IsAffine V.base] [IsFinite (D.rep V).hom] [Flat (D.rep V).hom]
  [LocallyOfFinitePresentation (D.rep V).hom] (hP : P.IsRigid)

private abbrev classifying := D.toDoubleQuotient R hf hl hs (mark RU)

include RU hf hl hs hP in
/-- The classifying map of the universal marking identifies the base of a representing
elliptic family with the double quotient. -/
def fineBaseIsoDoubleQuotient : U.base ≅ D.doubleQuotient R := by
  let π := D.doubleQuotientπ R
  let c := classifying D R RU hf hl hs
  let q := D.isColimitDoubleQuotientCofork R hP
  let s := toFine R RU
  let e : D.doubleQuotient R ⟶ U.base :=
    Cofork.IsColimit.desc q s.base (toFine_coequalizes D R RU)
  have hπe : π ≫ e = s.base :=
    Cofork.IsColimit.π_desc' q _ _
  have hsc : s.base ≫ c = π := by
    have hmark : P.map s.op (mark RU) = (R.homEquiv (𝟙 V)).1 :=
      (RU.homEquiv_eq s).symm.trans (RU.homEquiv.apply_symm_apply _)
    rw [← D.toDoubleQuotient_map R hf hl hs, hmark,
      D.toDoubleQuotient_fst_homEquiv R hf hl hs, EllObj.id_base, Category.id_comp]
  have : IsFinite π := D.isFinite_doubleQuotientπ R hP
  have : Flat π := D.flat_doubleQuotientπ R hP
  have : LocallyOfFinitePresentation π := D.locallyOfFinitePresentation_doubleQuotientπ R hP
  have : Surjective π := D.surjective_doubleQuotientπ R hP
  have hec : e ≫ c = 𝟙 _ := (cancel_epi π).mp <| by
    rw [← Category.assoc, hπe, hsc, Category.comp_id]
  let g := U.baseChangeFunctorHom (D.rep U)
  let t := R.homEquiv.symm (P.map g.op (mark RU), D.universal U)
  have hts : t ≫ s = g := RU.homEquiv.injective <| by
    rw [toFine_homEquiv]
    exact (congrArg Prod.fst (R.homEquiv.apply_symm_apply _)).trans (RU.homEquiv_eq g).symm
  have htsb : t.base ≫ s.base = g.base := congrArg EllObj.Hom.base hts
  have : Flat g.base := (D.hasProperty_iff).mp hf U
  have : LocallyOfFinitePresentation g.base := (D.hasProperty_iff).mp hl U
  have : Surjective g.base := (D.hasProperty_iff).mp hs U
  refine ⟨c, e, (cancel_epi g.base).mp ?_, hec⟩
  calc
    g.base ≫ c ≫ e = t.base ≫ (s.base ≫ c) ≫ e := by
      rw [← htsb, Category.assoc, Category.assoc]
    _ = t.base ≫ s.base := by rw [hsc, hπe]
    _ = g.base ≫ 𝟙 _ := htsb.trans (Category.comp_id _).symm

@[simp]
theorem fineBaseIsoDoubleQuotient_hom :
    (fineBaseIsoDoubleQuotient D R RU hf hl hs hP).hom = classifying D R RU hf hl hs :=
  rfl

end Comparison

section FullLevel

open IgusaPrincipalMass

variable (K : Type u) [Field K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (h₃ : 3 ≤ N)

private abbrev Base := Spec (.of K)
private abbrev P := ModuliProblem.gamma (Base K) N
private abbrev δ := principalRigidifier K
private abbrev D := (δ K).relRep
private abbrev Δ := ModuliProblem.gammaRelRepData (Base K) N
private abbrev V := (δ K).family.baseChangeFunctor.obj ((Δ K N).rep (δ K).family)
private abbrev R := (Δ K N).tensorRepresentableBy (δ K).represents

private instance affineV : IsAffine (V K N).base := by
  let : IsAffine (δ K).family.base := (δ K).affine
  let : IsFinite ((Δ K N).rep (δ K).family).hom :=
    ((Δ K N).hasProperty_iff).mp (ModuliProblem.hasProperty_isFinite_gammaRelRepData _ _) _
  change IsAffine ((Δ K N).rep (δ K).family).left
  exact isAffine_of_isAffineHom ((Δ K N).rep (δ K).family).hom

private instance finiteD : IsFinite ((D K).rep (V K N)).hom :=
  ((D K).hasProperty_iff).mp (δ K).finite _

private instance etaleD (X : EllObj (Base K)) : Etale ((D K).rep X).hom :=
  ((D K).hasProperty_iff).mp (δ K).etale _

private theorem flatD : (D K).HasProperty @Flat :=
  ((D K).hasProperty_iff).mpr fun X ↦ by
    let := etaleD K X
    infer_instance

private theorem lfpD : (D K).HasProperty @LocallyOfFinitePresentation :=
  ((D K).hasProperty_iff).mpr fun X ↦ by
    let := etaleD K X
    infer_instance

private abbrev U := (fineFullLevel K N hN h₃).1
private abbrev RU := (fineFullLevel K N hN h₃).2

/-- The fine full-level family has the actual double quotient as its moduli scheme. -/
def fineBaseIso : (U K N hN h₃).base ≅ fullLevelScheme K N :=
  fineBaseIsoDoubleQuotient (D K) (R K N) (RU K N hN h₃) (flatD K) (lfpD K)
    (δ K).surjective <|
    ModuliProblem.isRigid_gamma _ N
      (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) h₃

/-- The universal elliptic family, based on the exact full-level scheme used in Lemma 7.2. -/
abbrev universalFamily : EllObj (Base K) :=
  (U K N hN h₃).baseChangeFunctor.obj (Over.mk (fineBaseIso K N hN h₃).inv)

@[simp]
theorem universalFamily_base :
    (universalFamily K N hN h₃).base = fullLevelScheme K N :=
  rfl

private abbrev pullbackToFine : universalFamily K N hN h₃ ⟶ U K N hN h₃ :=
  (U K N hN h₃).baseChangeFunctorHom (Over.mk (fineBaseIso K N hN h₃).inv)

/-- The full Drinfeld level structure on the universal elliptic curve. -/
def universalMark : (P K N).obj (op (universalFamily K N hN h₃)) :=
  (P K N).map (pullbackToFine K N hN h₃).op (mark (RU K N hN h₃))

@[simp]
theorem classify_universalMark :
    classifyFullLevel (universalMark K N hN h₃) = 𝟙 (fullLevelScheme K N) := by
  rw [universalMark, classifyFullLevel_map, EllObj.baseChangeFunctorHom_base]
  exact (fineBaseIso K N hN h₃).inv_hom_id

@[simp]
theorem universalFamily_structureMap :
    (universalFamily K N hN h₃).structureMap = (fullLevelSchemeOver K N hN h₃).hom := by
  rw [← classifyFullLevel_comp_structure hN h₃ (universalMark K N hN h₃),
    classify_universalMark]
  exact Category.id_comp _

/-- The transported elliptic family represents full level. -/
def universalRepresentableBy : (P K N).RepresentableBy (universalFamily K N hN h₃) := by
  let g := pullbackToFine K N hN h₃
  have : IsIso g := (EllObj.isIso_iff_isIso_base _ _).mpr
    (inferInstanceAs (IsIso (fineBaseIso K N hN h₃).inv))
  exact (RU K N hN h₃).ofIsoObj (asIso g)

/-- A full-level structure on any family is represented by its classifying morphism on the
actual full-level scheme. The resulting arrow of elliptic families is cartesian. -/
theorem existsUnique_universalFamily
    {X : EllObj (Base K)} (α : (P K N).obj (op X)) :
    ∃! g : X ⟶ universalFamily K N hN h₃,
      g.base = classifyFullLevel α ∧ (P K N).map g.op (universalMark K N hN h₃) = α := by
  let R := universalRepresentableBy K N hN h₃
  have hR : R.homEquiv (𝟙 _) = universalMark K N hN h₃ := by
    change (RU K N hN h₃).homEquiv (𝟙 _ ≫ pullbackToFine K N hN h₃) = _
    rw [Category.id_comp, (RU K N hN h₃).homEquiv_eq]
    rfl
  let g := R.homEquiv.symm α
  have hg : (P K N).map g.op (universalMark K N hN h₃) = α := by
    rw [← hR, ← R.homEquiv_eq, Equiv.apply_symm_apply]
  have hgbase : g.base = classifyFullLevel α := by
    rw [← hg, classifyFullLevel_map, classify_universalMark]
    exact (Category.comp_id _).symm
  refine ⟨g, ⟨hgbase, hg⟩, fun g' hg' ↦ R.homEquiv.injective ?_⟩
  rw [R.homEquiv_eq g', hR, hg'.2, Equiv.apply_symm_apply]

#print axioms fineBaseIso
#print axioms classify_universalMark
#print axioms existsUnique_universalFamily

end FullLevel

end

end IgusaFullLevelUniversal
