import IgusaFullLevelUniversalComponent
import SupersingularGonality

/-!
# Forgetting the second generator of a full tame marking

For two fine moduli problems and a transformation between them, the
forgetful map is the pullback of a section of the relative representing
scheme for the target. Where both problems are relatively finite étale,
this gives a finite étale forgetful map on their actual fine schemes.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem

namespace IgusaTameForgetOne

noncomputable section

universe u

section Relative

variable {B : Scheme.{u}} {P Q : ModuliProblem B} {U V : EllObj B}
    (R : P.RepresentableBy U) (S : Q.RepresentableBy V) (η : P ⟶ Q)

private abbrev pMark := R.homEquiv (𝟙 U)
private abbrev qMark := S.homEquiv (𝟙 V)

/-- The map of representing families induced by a transformation of moduli problems. -/
def forgetFamilyHom : U ⟶ V := S.homEquiv.symm (η.app (op U) (pMark R))

private theorem forgetFamilyHom_mark : Q.map (forgetFamilyHom R S η).op (qMark S) =
    η.app (op U) (pMark R) :=
  ((S.homEquiv_eq _).symm.trans (Equiv.apply_symm_apply _ _))

private theorem map_mark_naturality {X Y : EllObj B} (f : X ⟶ Y)
    (β : P.obj (op Y)) :
    η.app (op X) (P.map f.op β) = Q.map f.op (η.app (op Y) β) := by
  exact congrArg (fun h => h β) (η.naturality f.op)

private theorem forgetFamilyHom_comp {X : EllObj B} (α : P.obj (op X)) :
    R.homEquiv.symm α ≫ forgetFamilyHom R S η = S.homEquiv.symm (η.app (op X) α) := by
  let k := R.homEquiv.symm α
  apply S.homEquiv.injective
  change S.homEquiv (k ≫ forgetFamilyHom R S η) = _
  have hf : S.homEquiv (forgetFamilyHom R S η) = η.app (op U) (pMark R) :=
    S.homEquiv.apply_symm_apply _
  rw [S.homEquiv_comp, hf, ← map_mark_naturality, ← R.homEquiv_eq k]
  simp only [k, Equiv.apply_symm_apply]

variable (D : P.RelRepData) (E : Q.RelRepData)

private abbrev A (V : EllObj B) := D.rep V
private abbrev Z (V : EllObj B) := E.rep V
private abbrev I (V : EllObj B) := Over.mk (𝟙 V.base)
private abbrev f := forgetFamilyHom R S η
private abbrev F := Over.mk (f R S η).base

private def aOver : A D V ⟶ Z E V :=
  (E.representableBy V).homEquiv.symm
    (η.app (op (V.baseChangeFunctor.obj (A D V))) (D.universal V))

private def bOver : I V ⟶ Z E V :=
  (E.representableBy V).homEquiv.symm
    (Q.map (V.baseChangeFunctorHom (I V)).op (qMark S))

private def jOver : F R S η ⟶ A D V :=
  (D.representableBy V).homEquiv.symm (R.homEquiv (EllObj.isoBaseChange (f R S η)).inv)

private theorem eq_over_iff_mark {T : Over V.base} (s : T ⟶ A D V) (t : T ⟶ I V) :
    s ≫ aOver η D E = t ≫ bOver S E ↔
      η.app (op (V.baseChangeFunctor.obj T)) ((D.representableBy V).homEquiv s) =
        Q.map (V.baseChangeFunctorHom T).op (qMark S) := by
  rw [← (E.representableBy V).homEquiv.injective.eq_iff]
  rw [(E.representableBy V).homEquiv_comp, (E.representableBy V).homEquiv_comp]
  change Q.map (V.baseChangeFunctor.map s).op
      ((E.representableBy V).homEquiv (aOver η D E)) =
    Q.map (V.baseChangeFunctor.map t).op ((E.representableBy V).homEquiv (bOver S E)) ↔ _
  have ha : (E.representableBy V).homEquiv (aOver η D E) =
      η.app (op (V.baseChangeFunctor.obj (A D V))) (D.universal V) :=
    (E.representableBy V).homEquiv.apply_symm_apply _
  have hb : (E.representableBy V).homEquiv (bOver S E) =
      Q.map (V.baseChangeFunctorHom (I V)).op (qMark S) :=
    (E.representableBy V).homEquiv.apply_symm_apply _
  have hs : (D.representableBy V).homEquiv s =
      P.map (V.baseChangeFunctor.map s).op (D.universal V) :=
    (D.representableBy V).homEquiv_eq s
  rw [ha, hb, ← map_mark_naturality, ← hs]
  rw [← Functor.map_comp_apply, ← op_comp, EllObj.baseChangeFunctor_map_baseChangeFunctorHom]

private theorem classifying_comp_of_eq {T : Over V.base} (s : T ⟶ A D V)
    (t : T ⟶ I V) (h : s ≫ aOver η D E = t ≫ bOver S E) :
    R.homEquiv.symm ((D.representableBy V).homEquiv s) ≫ f R S η =
      V.baseChangeFunctorHom T := by
  let k := R.homEquiv.symm ((D.representableBy V).homEquiv s)
  apply S.homEquiv.injective
  change S.homEquiv (k ≫ f R S η) = S.homEquiv _
  have hf : S.homEquiv (f R S η) = η.app (op U) (pMark R) :=
    S.homEquiv.apply_symm_apply _
  rw [S.homEquiv_comp, hf, ← map_mark_naturality, ← R.homEquiv_eq k, S.homEquiv_eq]
  change _ = Q.map (V.baseChangeFunctorHom T).op (qMark S)
  have he : R.homEquiv k = (D.representableBy V).homEquiv s :=
    R.homEquiv.apply_symm_apply _
  rw [he]
  exact (eq_over_iff_mark S η D E s t).mp h

private theorem jOver_mark :
    (D.representableBy V).homEquiv (jOver R S η D) =
      R.homEquiv (EllObj.isoBaseChange (f R S η)).inv :=
  (D.representableBy V).homEquiv.apply_symm_apply _

private theorem forget_square : IsPullback (jOver R S η D).left (f R S η).base
    (aOver η D E).left (bOver S E).left := by
  let tU : F R S η ⟶ I V := Over.homMk (f R S η).base (Category.comp_id _)
  have heq : jOver R S η D ≫ aOver η D E = tU ≫ bOver S E := by
    apply (eq_over_iff_mark S η D E _ _).mpr
    rw [jOver_mark, R.homEquiv_eq, map_mark_naturality,
      ← forgetFamilyHom_mark R S η, ← Functor.map_comp_apply, ← op_comp,
      EllObj.isoBaseChange_inv_comp]
  have hw : (jOver R S η D).left ≫ (aOver η D E).left =
       (f R S η).base ≫ (bOver S E).left :=
    congrArg CommaMorphism.left heq
  apply IsPullback.of_isLimit' ⟨hw⟩
  let T (s : PullbackCone (aOver η D E).left (bOver S E).left) := Over.mk s.snd
  let u (s : PullbackCone (aOver η D E).left (bOver S E).left) : T s ⟶ A D V :=
    Over.homMk s.fst (by
      change s.fst ≫ (D.rep V).hom = s.snd
      rw [← Over.w (aOver η D E), ← Category.assoc, s.condition, Category.assoc,
        Over.w (bOver S E)]
      exact Category.comp_id _)
  let v (s : PullbackCone (aOver η D E).left (bOver S E).left) : T s ⟶ I V :=
    Over.homMk s.snd (Category.comp_id _)
  have huv (s) : u s ≫ aOver η D E = v s ≫ bOver S E :=
    Over.OverMorphism.ext s.condition
  let k (s) := R.homEquiv.symm ((D.representableBy V).homEquiv (u s))
  have hk (s) : k s ≫ f R S η = V.baseChangeFunctorHom (T s) :=
    classifying_comp_of_eq R S η D E _ _ (huv s)
  have hkb (s) : (k s).base ≫ (f R S η).base = s.snd :=
    congrArg EllObj.Hom.base (hk s)
  have liftCompatibility {T' : Over V.base} (m : T' ⟶ F R S η) :
      (D.representableBy V).homEquiv (m ≫ jOver R S η D) =
        R.homEquiv (V.baseChangeFunctor.map m ≫ (EllObj.isoBaseChange (f R S η)).inv) := by
    rw [(D.representableBy V).homEquiv_comp, jOver_mark, R.homEquiv_comp]
    rfl
  have liftComp {T' : Over V.base} (m : T' ⟶ F R S η) :
      (V.baseChangeFunctor.map m ≫ (EllObj.isoBaseChange (f R S η)).inv) ≫ f R S η =
        V.baseChangeFunctorHom T' := by
    rw [Category.assoc, EllObj.isoBaseChange_inv_comp,
      EllObj.baseChangeFunctor_map_baseChangeFunctorHom]
  refine PullbackCone.IsLimit.mk hw (fun s => (k s).base) ?_ hkb ?_
  · intro s
    let m : T s ⟶ F R S η := Over.homMk (k s).base (hkb s)
    have hmk : V.baseChangeFunctor.map m ≫ (EllObj.isoBaseChange (f R S η)).inv = k s :=
      EllObj.hom_ext_of_comp (f R S η) ((liftComp m).trans (hk s).symm) (by
        rw [EllObj.comp_base, EllObj.isoBaseChange_inv_base]
        exact Category.comp_id _)
    have hm : m ≫ jOver R S η D = u s := (D.representableBy V).homEquiv.injective <| by
      rw [liftCompatibility, hmk]
      exact R.homEquiv.apply_symm_apply _
    exact congrArg CommaMorphism.left hm
  · intro s m hm₁ hm₂
    let m' : T s ⟶ F R S η := Over.homMk m hm₂
    have hm : m' ≫ jOver R S η D = u s := Over.OverMorphism.ext hm₁
    have hmk : V.baseChangeFunctor.map m' ≫ (EllObj.isoBaseChange (f R S η)).inv = k s :=
      R.homEquiv.injective <| by
        rw [← liftCompatibility, hm]
        exact (R.homEquiv.apply_symm_apply _).symm
    have hbase := congrArg EllObj.Hom.base hmk
    rw [EllObj.comp_base, EllObj.isoBaseChange_inv_base] at hbase
    exact (Category.comp_id m).symm.trans hbase

/-- A forgetful map between fine problems is finite étale if the problems are
relatively finite étale. -/
theorem finiteEtale_forgetFamilyHom
    (hDf : D.HasProperty @IsFinite) (hDe : D.HasProperty @Etale)
    (hEf : E.HasProperty @IsFinite) (hEe : E.HasProperty @Etale) :
    IsFinite (forgetFamilyHom R S η).base ∧ Etale (forgetFamilyHom R S η).base := by
  have : IsFinite (D.rep V).hom := hDf V
  have : Etale (D.rep V).hom := hDe V
  have : IsFinite (E.rep V).hom := hEf V
  have : Etale (E.rep V).hom := hEe V
  have hb : (bOver S E).left ≫ (E.rep V).hom = 𝟙 _ := Over.w _
  have : IsFinite ((bOver S E).left ≫ (E.rep V).hom) := by rw [hb]; infer_instance
  have : Etale ((bOver S E).left ≫ (E.rep V).hom) := by rw [hb]; infer_instance
  have hf : IsFinite (bOver S E).left := IsFinite.of_comp _ (E.rep V).hom
  have he : Etale (bOver S E).left := Etale.of_comp _ (E.rep V).hom
  have hp := forget_square R S η D E
  have : IsFinite (jOver R S η D).left := MorphismProperty.of_isPullback hp.flip hf
  have : Etale (jOver R S η D).left := MorphismProperty.of_isPullback hp.flip he
  have hj : (jOver R S η D).left ≫ (D.rep V).hom = (f R S η).base := Over.w _
  rw [← hj]
  exact ⟨inferInstance, inferInstance⟩

end Relative

section FullLevel

open IgusaFullLevelUniversal IgusaPrincipalMass NajmanSupersingular.YOneModel

variable {K : Type u} [Field K] {N : ℕ} [NeZero N]
variable (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)

private abbrev Base (K : Type u) [Field K] := Spec (.of K)
private abbrev P (K : Type u) [Field K] (N : ℕ) [NeZero N] := gamma (Base K) N
private abbrev Q (K : Type u) [Field K] (N : ℕ) [NeZero N] := gammaOneNaive (Base K) N

omit [NeZero N] in
include hN in
private theorem residue_ne (x : Base K) : (N : (Base K).residueField x) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff x).mpr hN

private abbrev restrictFirst : P K N ⟶ Q K N :=
  gammaToGammaNaive (Base K) N (residue_ne hN) ≫ gammaNaiveToGammaOneNaive (Base K) N

/-- The naive single-point marking given by the first generator of a full Drinfeld marking. -/
def firstMark {X : EllObj (Base K)} (α : (P K N).obj (op X)) : (Q K N).obj (op X) :=
  (restrictFirst hN).app (op X) α

/-- On sections, the forgetful transformation restricts along `z ↦ (z, 0)`. -/
theorem firstMark_apply {X : EllObj (Base K)} (α : (P K N).obj (op X))
    (z : Multiplicative (ZMod N)) :
    (naiveLevelEquiv X (firstMark hN α)).val z =
      (gammaEquiv X α).val (.ofAdd (z.toAdd, 0)) := by
  change (naiveLevelEquiv X ((gammaNaiveToGammaOneNaive (Base K) N).app (op X)
    ((gammaToGammaNaive (Base K) N (residue_ne hN)).app (op X) α))).val z = _
  rw [naiveLevelEquiv_gammaNaiveToGammaOneNaive_app_apply,
    naiveLevelEquiv_gammaToGammaNaive_app]

private abbrev h3 : 3 ≤ N := (by decide : 3 ≤ 4).trans h4
private abbrev fullRep := universalRepresentableBy K N hN (h3 h4)
private abbrev oneRep := gammaOneNaiveRepresentableBy (B := Base K) h4
private abbrev forgetEll := forgetFamilyHom (fullRep hN h4) (oneRep (K := K) h4)
  (restrictFirst hN)

/-- The map of the actual fine schemes that retains the first generator. -/
def forgetOne (K : Type u) [Field K] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (h4 : 4 ≤ N) : fullLevelScheme K N ⟶ geometricCurve N K :=
  (forgetEll hN h4).base

@[reassoc]
theorem forgetOne_over :
    forgetOne K N hN h4 ≫ structureMap N K =
      (fullLevelSchemeOver K N hN (h3 h4)).hom :=
  (forgetEll hN h4).base_structureMap.trans (universalFamily_structureMap K N hN (h3 h4))

/-- The first generator viewed as a classifying morphism to the actual fine `Y₁(N)`. -/
def classifyFirstMark {X : EllObj (Base K)} (α : (P K N).obj (op X)) :
    X.base ⟶ geometricCurve N K :=
  ((oneRep (K := K) h4).homEquiv.symm (firstMark hN α)).base

private theorem classify_fullRep {X : EllObj (Base K)}
    (g : X ⟶ universalFamily K N hN (h3 h4)) :
    classifyFullLevel ((fullRep hN h4).homEquiv g) = g.base := by
  let F := fineFullLevel K N hN (h3 h4)
  let k := F.1.baseChangeFunctorHom (Over.mk (fineBaseIso K N hN (h3 h4)).inv)
  have hR : (fullRep hN h4).homEquiv (𝟙 _) = universalMark K N hN (h3 h4) := by
    change F.2.homEquiv (𝟙 _ ≫ k) = (P K N).map k.op (F.2.homEquiv (𝟙 _))
    rw [Category.id_comp, F.2.homEquiv_eq]
  rw [(fullRep hN h4).homEquiv_eq, hR, classifyFullLevel_map, classify_universalMark]
  exact Category.comp_id _

/-- Classifying a full marking and forgetting its second generator gives the classifying
map of its first generator on the same elliptic family. -/
@[reassoc]
theorem classifyFullLevel_forgetOne {X : EllObj (Base K)} (α : (P K N).obj (op X)) :
    classifyFullLevel α ≫ forgetOne K N hN h4 = classifyFirstMark hN h4 α := by
  let g := (fullRep hN h4).homEquiv.symm α
  have hg : (fullRep hN h4).homEquiv g = α := (fullRep hN h4).homEquiv.apply_symm_apply _
  have hb := classify_fullRep hN h4 g
  rw [hg] at hb
  rw [hb]
  exact congrArg EllObj.Hom.base
    (forgetFamilyHom_comp (fullRep hN h4) (oneRep (K := K) h4) (restrictFirst hN) α)

/-- A morphism in the fiber over the first generator of a fixed elliptic family
is represented by a full marking on that same elliptic family. -/
theorem exists_mark_of_forgetOne_fibre {X : EllObj (Base K)} (α : (P K N).obj (op X))
    (y : X.base ⟶ fullLevelScheme K N)
    (hy : y ≫ forgetOne K N hN h4 = classifyFirstMark hN h4 α) :
    ∃ β : (P K N).obj (op X), classifyFullLevel β = y ∧ firstMark hN β = firstMark hN α := by
  let k := (oneRep (K := K) h4).homEquiv.symm (firstMark hN α)
  let g := EllObj.Hom.lift (forgetEll hN h4) k y hy
  let β := (fullRep hN h4).homEquiv g
  refine ⟨β, classify_fullRep hN h4 g, ?_⟩
  apply (oneRep (K := K) h4).homEquiv.symm.injective
  change (oneRep (K := K) h4).homEquiv.symm ((restrictFirst hN).app (op X) β) = k
  rw [← forgetFamilyHom_comp (fullRep hN h4) (oneRep (K := K) h4) (restrictFirst hN)]
  change (fullRep hN h4).homEquiv.symm ((fullRep hN h4).homEquiv g) ≫ forgetEll hN h4 = k
  rw [Equiv.symm_apply_apply]
  exact EllObj.Hom.lift_comp _ _ _ _

/-- The map retaining the first generator is finite étale in tame level `N ≥ 4`. -/
theorem finiteEtale_forgetOne :
    IsFinite (forgetOne K N hN h4) ∧ Etale (forgetOne K N hN h4) :=
  finiteEtale_forgetFamilyHom (fullRep hN h4) (oneRep (K := K) h4) (restrictFirst hN)
    (gammaRelRepData (Base K) N) (gammaOneNaiveRelRepData (B := Base K) (N := N))
    (hasProperty_isFinite_gammaRelRepData _ _)
    (hasProperty_etale_gammaRelRepData _ _ (residue_ne hN))
    (hasProperty_isFinite_gammaOneNaiveRelRepData (residue_ne hN))
    (hasProperty_etale_gammaOneNaiveRelRepData (residue_ne hN))

/-- If the fine `Y₁(N)` curve is connected, every connected component of the
full-level scheme maps onto it through the first generator. -/
theorem forgetOne_image_connectedComponent [ConnectedSpace (geometricCurve N K)]
    (x : fullLevelScheme K N) :
    forgetOne K N hN h4 '' connectedComponent x = Set.univ := by
  let f := forgetOne K N hN h4
  have : IsFinite f := (finiteEtale_forgetOne hN h4).1
  have : Etale f := (finiteEtale_forgetOne hN h4).2
  have ho : IsOpen (connectedComponent x) := by
    rw [← IgusaFullLevelUniversal.componentOpen_coe K N hN (h3 h4) x]
    exact (IgusaFullLevelUniversal.componentOpen K N hN (h3 h4) x).isOpen
  apply IsClopen.eq_univ
  · exact ⟨f.isClosedMap _ isClosed_connectedComponent, f.isOpenMap _ ho⟩
  · exact ⟨f x, x, mem_connectedComponent, rfl⟩

#print axioms forgetOne_over
#print axioms firstMark_apply
#print axioms classifyFullLevel_forgetOne
#print axioms exists_mark_of_forgetOne_fibre
#print axioms finiteEtale_forgetOne
#print axioms forgetOne_image_connectedComponent

end FullLevel


end

end IgusaTameForgetOne
