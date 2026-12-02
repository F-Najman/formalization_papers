import IgusaTameForgetOne
import Theorem12GammaOneFibres

/-! The tame fine full-level family and its comparison with the actual field models. -/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaFullLevelUniversal IgusaPrincipalMass

namespace TheoremTwelve.ArithmeticFull
noncomputable section

universe u

variable {B : Scheme.{u}} (N : ℕ) [NeZero N]
variable (hN : ∀ b : B, (N : B.residueField b) ≠ 0)

/-- The first generator of a tame full marking gives a naive single-point marking. -/
abbrev firstGenerator : gamma B N ⟶ gammaOneNaive B N :=
  gammaToGammaNaive B N hN ≫ gammaNaiveToGammaOneNaive B N

private abbrev simultaneous (h4 : 4 ≤ N) :=
  (gammaRelRepData B N).tensorRepresentableBy
    (gammaOneNaiveRepresentableBy (B := B) h4)

/-- The fine full-level family over a base on which the level is invertible. -/
def fine (h3 : 3 ≤ N) : Σ U : EllObj B, (gamma B N).RepresentableBy U := by
  by_cases h : N = 3
  · subst N
    exact ⟨EllObj.universalLevelThree B, (gammaNaiveThreeRepresentableBy B).ofIso
      (gammaIsoGammaNaive B 3 hN).symm⟩
  · have h4 : 4 ≤ N := by omega
    exact ⟨_, graphRepresentableBy (firstGenerator N hN) (simultaneous N h4)⟩

abbrev family (h3 : 3 ≤ N) : EllObj B := (fine N hN h3).1
abbrev represents (h3 : 3 ≤ N) : (gamma B N).RepresentableBy (family N hN h3) :=
  (fine N hN h3).2

private abbrev threeOfFour (h4 : 4 ≤ N) : 3 ≤ N := (by decide : 3 ≤ 4).trans h4

/-- The arithmetic forgetful map to the fine scheme of points of order N. -/
abbrev forgetFirst (h4 : 4 ≤ N) : (family N hN (threeOfFour N h4)).base ⟶
    (EllObj.yOne B N).base :=
  (IgusaTameForgetOne.forgetFamilyHom (represents N hN (threeOfFour N h4))
    (gammaOneNaiveRepresentableBy (B := B) h4) (firstGenerator N hN)).base

theorem finiteEtale_forgetFirst (h4 : 4 ≤ N) :
    IsFinite (forgetFirst N hN h4) ∧ Etale (forgetFirst N hN h4) :=
  IgusaTameForgetOne.finiteEtale_forgetFamilyHom
    (represents N hN (threeOfFour N h4)) (gammaOneNaiveRepresentableBy (B := B) h4)
    (firstGenerator N hN) (gammaRelRepData B N) (gammaOneNaiveRelRepData (B := B) (N := N))
    (hasProperty_isFinite_gammaRelRepData B N) (hasProperty_etale_gammaRelRepData B N hN)
    (hasProperty_isFinite_gammaOneNaiveRelRepData hN)
    (hasProperty_etale_gammaOneNaiveRelRepData hN)

theorem forgetFirst_over (h4 : 4 ≤ N) :
    forgetFirst N hN h4 ≫ (EllObj.yOne B N).structureMap =
      (family N hN (threeOfFour N h4)).structureMap :=
  EllObj.Hom.base_structureMap _

/-- The arithmetic fine family is smooth of relative dimension one. -/
theorem smooth_family (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (family N hN (threeOfFour N h4)).structureMap := by
  let _ := (finiteEtale_forgetFirst N hN h4).2
  let _ := EllObj.smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
  rw [← forgetFirst_over N hN h4]
  change SmoothOfRelativeDimension (0 + 1) _
  infer_instance

/-- Full level is affine over an affine base. -/
theorem affine_family (h4 : 4 ≤ N) [IsAffine B] :
    IsAffine (family N hN (threeOfFour N h4)).base := by
  let _ := EllObj.isAffine_yOne_base B N hN
  let _ := (finiteEtale_forgetFirst N hN h4).1
  exact isAffine_of_isAffineHom (forgetFirst N hN h4)

section BaseChange

variable {S : Scheme.{u}} (t : S ⟶ B)

private def postcompose (X : EllObj S) : EllObj B :=
  ⟨X.base, X.structureMap ≫ t, X.curve⟩

private def postcomposeHom {X Y : EllObj S} (f : X ⟶ Y) :
    postcompose t X ⟶ postcompose t Y where
  base := f.base
  base_structureMap := by change f.base ≫ Y.structureMap ≫ t = X.structureMap ≫ t; simp
  total := f.total
  isPullback := f.isPullback
  zero_total := f.zero_total

variable {U : EllObj B} (R : (gamma B N).RepresentableBy U)

private abbrev changedOver : Over U.base := Over.mk (pullback.fst U.structureMap t)

private abbrev changedProjection : U.baseChangeFunctor.obj (changedOver t) ⟶ U :=
  U.baseChangeFunctorHom (changedOver t)

/-- Pull back a representing family to the new base. -/
def changedFamily : EllObj S :=
  ⟨pullback U.structureMap t, pullback.snd _ _, (U.baseChangeFunctor.obj (changedOver t)).curve⟩

private def changedHom : postcompose t (changedFamily (U := U) t) ⟶ U where
  base := (changedProjection (U := U) t).base
  base_structureMap := pullback.condition
  total := (changedProjection (U := U) t).total
  isPullback := (changedProjection (U := U) t).isPullback
  zero_total := (changedProjection (U := U) t).zero_total

private def changedLift {X : EllObj S} (g : postcompose t X ⟶ U) :
    X ⟶ changedFamily (U := U) t := by
  let b := pullback.lift g.base X.structureMap g.base_structureMap
  let f := EllObj.Hom.lift (changedHom t) g b (pullback.lift_fst _ _ _)
  exact ⟨b, pullback.lift_snd _ _ _, f.total, f.isPullback, f.zero_total⟩

private theorem changedLift_comp {X : EllObj S} (g : postcompose t X ⟶ U) :
    postcomposeHom t (changedLift t g) ≫ changedHom t = g :=
  EllObj.Hom.lift_comp (changedHom t) g _ (pullback.lift_fst _ _ _)

private theorem changedLift_unique {X : EllObj S} (g : X ⟶ changedFamily (U := U) t) :
    changedLift t (postcomposeHom t g ≫ changedHom t) = g := by
  let f := changedLift t (postcomposeHom t g ≫ changedHom t)
  have hc : postcomposeHom t f ≫ changedHom t = postcomposeHom t g ≫ changedHom t :=
    changedLift_comp t _
  have hb : (postcomposeHom t f).base = (postcomposeHom t g).base := by
    apply pullback.hom_ext
    · exact congrArg EllObj.Hom.base hc
    · exact f.base_structureMap.trans g.base_structureMap.symm
  have hf : postcomposeHom t f = postcomposeHom t g :=
    EllObj.hom_ext_of_comp (changedHom t) hc hb
  exact EllObj.hom_ext (congrArg
    (fun k : postcompose t X ⟶ postcompose t (changedFamily (U := U) t) ↦ k.total) hf)

/-- The universal property of a tame full-level family is preserved by base change. -/
def changedRepresents : (gamma S N).RepresentableBy (changedFamily (U := U) t) where
  homEquiv {X} :=
    { toFun := fun f ↦ R.homEquiv (postcomposeHom t f ≫ changedHom t)
      invFun := fun α ↦ changedLift t (R.homEquiv.symm α)
      left_inv := fun f ↦ by
        dsimp only
        rw [Equiv.symm_apply_apply, changedLift_unique]
      right_inv := fun α ↦ by
        dsimp only
        rw [changedLift_comp]
        exact (R.homEquiv (X := postcompose t X)).apply_symm_apply α }
  homEquiv_comp f g := by
    change R.homEquiv ((postcomposeHom t f ≫ postcomposeHom t g) ≫ changedHom t) = _
    rw [Category.assoc, R.homEquiv_comp]
    rfl

variable {V : EllObj S} (Q : (gamma S N).RepresentableBy V)

private def repHom {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*} {X Y : C}
    (RX : F.RepresentableBy X) (RY : F.RepresentableBy Y) : X ⟶ Y :=
  RY.homEquiv.symm (RX.homEquiv (𝟙 X))

private theorem repHom_comp {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*} {X Y : C}
    (RX : F.RepresentableBy X) (RY : F.RepresentableBy Y) :
    repHom RX RY ≫ repHom RY RX = 𝟙 X := by
  apply RX.homEquiv.injective
  have h₁ : RY.homEquiv (repHom RX RY) = RX.homEquiv (𝟙 X) :=
    RY.homEquiv.apply_symm_apply _
  have h₂ : RX.homEquiv (repHom RY RX) = RY.homEquiv (𝟙 Y) :=
    RX.homEquiv.apply_symm_apply _
  rw [RX.homEquiv_comp, h₂, ← RY.homEquiv_eq, h₁]

/-- Comparison with any chosen representing family over the new base. -/
def changedFamilyIso : changedFamily (U := U) t ≅ V where
  hom := repHom (changedRepresents N t R) Q
  inv := repHom Q (changedRepresents N t R)
  hom_inv_id := repHom_comp _ _
  inv_hom_id := repHom_comp _ _

/-- The comparison of full-level bases commutes with the maps to the new base. -/
def changedBaseIso : pullback U.structureMap t ≅ V.base :=
  (EllObj.forget S ⋙ Over.forget S).mapIso (changedFamilyIso N t R Q)

@[reassoc]
theorem changedBaseIso_over :
    (changedBaseIso N t R Q).hom ≫ V.structureMap = pullback.snd _ _ :=
  (changedFamilyIso N t R Q).hom.base_structureMap

end BaseChange

section Fields

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ B)
variable (hK : (N : K) ≠ 0) (h3 : 3 ≤ N)

/-- The field fibre agrees with the full-level scheme used for the supersingular bound. -/
def fieldIso : pullback (family N hN h3).structureMap t ≅ fullLevelScheme K N :=
  changedBaseIso N t (represents N hN h3) (universalRepresentableBy K N hK h3)

@[reassoc]
theorem fieldIso_over :
    (fieldIso N hN t hK h3).hom ≫ (fullLevelSchemeOver K N hK h3).hom =
      pullback.snd _ _ := by
  rw [← universalFamily_structureMap K N hK h3]
  exact changedBaseIso_over N t _ _

/-- Project the actual fine field model to the arithmetic representing family. -/
abbrev fieldProjection := (fieldIso N hN t hK h3).inv ≫ pullback.fst _ _

/-- On a classifying point, the field projection forgets only the base field.
The resulting arrow is classified by the same full marking over the arithmetic base. -/
theorem classify_fieldProjection {E : EllObj (Spec (.of K))}
    (β : (gamma (Spec (.of K)) N).obj (op E)) :
    classifyFullLevel β ≫ fieldProjection N hN t hK h3 =
      (((represents N hN h3).homEquiv (X := postcompose t E)).symm β).base := by
  let Q := universalRepresentableBy K N hK h3
  let R := represents N hN h3
  let R' := changedRepresents N t R
  let v := Q.homEquiv.symm β
  let e := changedFamilyIso N t R Q
  have he : R'.homEquiv e.inv = Q.homEquiv (𝟙 _) := R'.homEquiv.apply_symm_apply _
  have hv : R'.homEquiv (v ≫ e.inv) = β := by
    rw [R'.homEquiv_comp, he, ← Q.homEquiv_eq]
    exact Q.homEquiv.apply_symm_apply _
  have h := (R.homEquiv (X := postcompose t E)).symm_apply_eq.mpr hv.symm
  have hm : Q.homEquiv (𝟙 _) = universalMark K N hK h3 := by
    let F := fineFullLevel K N hK h3
    let k := F.1.baseChangeFunctorHom (Over.mk (fineBaseIso K N hK h3).inv)
    change F.2.homEquiv (𝟙 _ ≫ k) = (gamma (Spec (.of K)) N).map k.op (F.2.homEquiv (𝟙 _))
    rw [Category.id_comp, F.2.homEquiv_eq]
  have hvbase : classifyFullLevel β = v.base := by
    rw [← show Q.homEquiv v = β from Q.homEquiv.apply_symm_apply _, Q.homEquiv_eq, hm,
      classifyFullLevel_map, classify_universalMark]
    exact Category.comp_id _
  rw [hvbase, h]
  exact (Category.assoc _ _ _).symm

end Fields

section AffineBase

omit [NeZero N] in
/-- A unit level has nonzero image in each residue field of an affine base. -/
theorem affineLevel_nonzero {R : Type u} [CommRing R] (hu : IsUnit (N : R))
    (x : Spec (.of R)) : (N : (Spec (.of R)).residueField x) ≠ 0 := by
  let : x.asIdeal.IsPrime := x.isPrime
  let r := (Scheme.Spec.residueFieldIso (.of R) x).inv
  exact (show IsUnit (N : (Spec (.of R)).residueField x) from by
    simpa only [map_natCast] using
      (hu.map (algebraMap R x.asIdeal.ResidueField)).map r.hom).ne_zero

end AffineBase

section GoodPrime

open SectionFive.GoodPrime

variable (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ N)

include hp in
omit [NeZero N] in
private theorem levelUnit : IsUnit (N : DVR p) := by
  simpa only [map_natCast] using ((IsLocalization.AtPrime.isUnit_to_map_iff
    (DVR p) (prime p).asIdeal (N : ℤ)).mpr
      (fun h ↦ level_nonzero_residue p N hp (by simpa using RingHom.mem_ker.mp h)))

abbrev goodPrimeLevel : ∀ b : Spec (.of (DVR p)), (N : (Spec (.of (DVR p))).residueField b) ≠ 0 :=
  affineLevel_nonzero N (levelUnit N p hp)

/-- The open arithmetic scheme of full tame level over `ℤ_(p)`. -/
abbrev goodPrimeFamily (h4 : 4 ≤ N) : EllObj (Spec (.of (DVR p))) :=
  family N (goodPrimeLevel N p hp) (threeOfFour N h4)

instance goodPrimeFamily_affine (h4 : 4 ≤ N) : IsAffine (goodPrimeFamily N p hp h4).base :=
  affine_family N (goodPrimeLevel N p hp) h4

instance goodPrimeFamily_smooth (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (goodPrimeFamily N p hp h4).structureMap :=
  smooth_family N (goodPrimeLevel N p hp) h4

/-- Field fibres of the good-prime open family are the actual fine field schemes. -/
def goodPrimeFieldIso (h4 : 4 ≤ N) {K : Type} [Field K] (a : DVR p →+* K)
    (hK : (N : K) ≠ 0) :
    pullback (goodPrimeFamily N p hp h4).structureMap (fieldBase p a) ≅
      fullLevelScheme K N :=
  fieldIso N (goodPrimeLevel N p hp) (fieldBase p a) hK (threeOfFour N h4)

@[reassoc]
theorem goodPrimeFieldIso_over (h4 : 4 ≤ N) {K : Type} [Field K] (a : DVR p →+* K)
    (hK : (N : K) ≠ 0) :
    (goodPrimeFieldIso N p hp h4 a hK).hom ≫ (fullLevelSchemeOver K N hK
      (threeOfFour N h4)).hom = pullback.snd _ _ :=
  fieldIso_over N (goodPrimeLevel N p hp) (fieldBase p a) hK (threeOfFour N h4)

end GoodPrime

#print axioms fine
#print axioms finiteEtale_forgetFirst
#print axioms smooth_family
#print axioms affine_family
#print axioms goodPrimeFamily_smooth
#print axioms fieldIso
#print axioms fieldIso_over
#print axioms goodPrimeFieldIso
#print axioms goodPrimeFieldIso_over

end
end TheoremTwelve.ArithmeticFull
