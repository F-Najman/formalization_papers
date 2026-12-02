import IgusaPrescribedGlobal
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.Etale
import TauCeti.Data.ZMod.Torsion
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Splitting the tame torsion over a common étale trait -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj ModuliProblem NajmanSupersingular IgusaPrincipalMass
open scoped TensorProduct

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (M : ℕ) [NeZero M]

private abbrev localModel := EllObj.mk (Spec (.of R)) (𝟙 _) W.toEllipticCurveGeom

/-- A coefficient map gives the specified Weierstrass model as the
cartesian pullback of the curve over its original coefficient ring. -/
def splitSectionModelHom {A B : Type u} [CommRing A] [CommRing B]
    (V : WeierstrassCurve A) [V.IsElliptic] (f : A →+* B) :
    EllObj.mk (Spec (.of B)) (Spec.map (CommRingCat.ofHom f))
      (V.map f).toEllipticCurveGeom ⟶ localModel V where
  base := Spec.map (CommRingCat.ofHom f)
  base_structureMap := (Category.comp_id _).symm
  total := (V.map f).toEllipticCurveGeomIso.hom ≫ V.projModelBaseChange f ≫
    V.toEllipticCurveGeomIso.inv
  isPullback := V.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange f
  zero_total := V.zero_toEllipticCurveGeomIso_hom_projModelBaseChange f

/-- The actual full-level marking cover of this elliptic model. -/
abbrev splittingMarkCover : Over (Spec (.of R)) :=
  (gammaRelRepData (Spec (.of R)) M).rep (localModel W)

instance splittingMarkCover_finite : IsFinite (splittingMarkCover W M).hom :=
  hasProperty_isFinite_gammaRelRepData _ _ (localModel W)

/-- The marking cover is étale when the level is invertible on the base. -/
theorem splittingMarkCover_etale (hM : IsUnit (M : R)) :
    Etale (splittingMarkCover W M).hom := by
  apply hasProperty_etale_gammaRelRepData _ M _ (localModel W)
  intro x
  let f := (Spec.preimage ((Spec (.of R)).fromSpecResidueField x)).hom
  exact (by simpa only [map_natCast] using (hM.map f).ne_zero)

private theorem exists_algebraicClosure_residue_mark [IsLocalRing R] (hM : IsUnit (M : R)) :
    ∃ x : (splittingMarkCover W M).left, (splittingMarkCover W M).hom x = closedPoint R := by
  let F := AlgebraicClosure (ResidueField R)
  let f := (algebraMap (ResidueField R) F).comp (residue R)
  let W' := W.map f
  have hF : (M : F) ≠ 0 := by
    simpa only [map_natCast] using (hM.map f).ne_zero
  let : W'.IsElliptic := WeierstrassCurve.instIsEllipticMap W f
  let β := (fullLevelEquivBasis W' M hF).symm (W'.nonempty_basis_torsionBy M hF).some
  let q := splitSectionModelHom W f
  let mark : (gamma (Spec (.of R)) M).obj
      (op (EllObj.mk (Spec (.of F)) (Spec.map (CommRingCat.ofHom f)) W'.toEllipticCurveGeom)) :=
    (gammaEquiv _).symm ((gammaEquiv (weierstrassEllObj W')) β)
  let q' := (gamma (Spec (.of R)) M).map (EllObj.isoBaseChange q).inv.op mark
  let j : Over.mk q.base ⟶ splittingMarkCover W M :=
    ((gammaRelRepData (Spec (.of R)) M).representableBy (localModel W)).homEquiv.symm q'
  refine ⟨j.left (closedPoint F), ?_⟩
  have h := congrArg (fun a : Spec (.of F) ⟶ Spec (.of R) ↦ a (closedPoint F)) (Over.w j)
  change _ = Spec.map (CommRingCat.ofHom f) (closedPoint F) at h
  apply h.trans
  rw [show CommRingCat.ofHom f = (CommRingCat.ofHom (residue R) ≫
    CommRingCat.ofHom (algebraMap (ResidueField R) F)) by rfl, Spec.map_comp]
  change CommRingCat.localClosedPoint (.of R)
    ((Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) F))) (closedPoint F)) = _
  rw [Subsingleton.elim ((Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) F)))
    (closedPoint F)) default, CommRingCat.localClosedPoint_apply]

section Trait

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- A common unramified trait carrying a full tame marking. It is an affine
localization of a finite étale algebra over the original DVR. The chosen
localization is étale and sends every uniformizer to a uniformizer. -/
theorem exists_splitMarking_over_etale_trait (hM : IsUnit (M : R)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S), Module.Finite R S ∧ Algebra.Etale R S ∧
      ∃ (g : S) (_ : IsDomain (Localization.Away g)) (_ : IsDiscreteValuationRing (Localization.Away g)),
        let B := Localization.Away g
        IsLocalHom (algebraMap R B) ∧ Algebra.Etale R B ∧
        (∀ π : R, Irreducible π → Irreducible (algebraMap R B π)) ∧
        Nonempty ((gamma (Spec (.of R)) M).obj (op
          (EllObj.mk (Spec (.of B)) (Spec.algebraMap R B)
            (W.map (algebraMap R B)).toEllipticCurveGeom))) := by
  let U := splittingMarkCover W M
  let u := U.hom
  let : IsFinite u := splittingMarkCover_finite W M
  let : Etale u := splittingMarkCover_etale W M hM
  let : IsAffine U.left := isAffine_of_isAffineHom u
  let S := Γ(U.left, ⊤)
  obtain ⟨f, hf⟩ := Spec.map_surjective (U.left.isoSpec.inv ≫ u)
  let : Algebra R S := f.hom.toAlgebra
  have hEt : Etale (Spec.map f) := hf.symm ▸
    inferInstanceAs (Etale (U.left.isoSpec.inv ≫ u))
  have hFin : IsFinite (Spec.map f) := hf.symm ▸
    inferInstanceAs (IsFinite (U.left.isoSpec.inv ≫ u))
  let : Algebra.Etale R S :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hEt)
  let : Module.Finite R S := (IsFinite.SpecMap_iff _).mp hFin
  obtain ⟨x, hx⟩ := exists_algebraicClosure_residue_mark W M hM
  let p := U.left.isoSpec.hom x
  have hp : Spec.map f p = closedPoint R := by
    rw [hf]
    exact (congrArg u (congrArg (fun g : U.left ⟶ U.left ↦ g x)
      U.left.isoSpec.hom_inv_id)).trans hx
  let : p.asIdeal.IsPrime := p.isPrime
  obtain ⟨g, hg, _, hD, hDV, hloc, hπ⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_notMem_isLocalization_atPrime_away_of_etale
      (R := R) (S := S) p.asIdeal (congrArg PrimeSpectrum.asIdeal hp)
  let B := Localization.Away g
  let : IsDomain B := hD
  let : IsDiscreteValuationRing B := hDV
  let : Algebra.Etale R B := inferInstance
  let v : Spec (.of B) ⟶ U.left := Spec.algebraMap S B ≫ U.left.isoSpec.inv
  have hv : v ≫ u = Spec.algebraMap R B := by
    change (Spec.algebraMap S B ≫ U.left.isoSpec.inv) ≫ u = _
    rw [Category.assoc, ← hf]
    change Spec.map (CommRingCat.ofHom (algebraMap S B)) ≫ Spec.map f = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (IsScalarTower.algebraMap_apply R S B a).symm
  let q := splitSectionModelHom W (algebraMap R B)
  let v' : Over.mk q.base ⟶ U := Over.homMk v hv
  let mark := ((gammaRelRepData (Spec (.of R)) M).representableBy (localModel W)).homEquiv v'
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, g, hD, hDV, hloc,
    inferInstance, hπ, ?_⟩
  exact ⟨(gamma (Spec (.of R)) M).map (EllObj.isoBaseChange q).hom.op mark⟩

end Trait

section FieldLifts

variable {B : Type u} [CommRing B] [IsDomain R] [IsDiscreteValuationRing R]
    [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra R B] [Algebra.Etale R B] [IsLocalHom (algebraMap R B)]

/-- A map from the original trait to a separably closed field extends through
any of its local étale extensions. -/
theorem exists_field_lift_of_etale_trait
    {L : Type u} [Field L] [IsSepClosed L] (f : R →+* L) :
    ∃ g : B →+* L, g.comp (algebraMap R B) = f := by
  let : Algebra R L := f.toAlgebra
  let D := L ⊗[R] B
  let : Algebra.Etale L D := inferInstance
  let : Module.FaithfullyFlat R B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : Nontrivial D := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  let : m.IsMaximal := hm
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  let : Algebra.IsSeparable L (D ⧸ m) := inferInstance
  let e := AlgEquiv.ofBijective (Algebra.ofId L (D ⧸ m))
    ⟨RingHom.injective _, IsSepClosed.algebraMap_surjective L (D ⧸ m)⟩
  let h := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ L m)
  let g : B →+* L := h.toRingHom.comp
    (Algebra.TensorProduct.includeRight : B →ₐ[R] D).toRingHom
  refine ⟨g, RingHom.ext fun a ↦ ?_⟩
  change h ((1 : L) ⊗ₜ[R] (algebraMap R B a)) = f a
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact h.commutes (f a)

private theorem fieldLift_injective {L : Type u} [Field L]
    (f : R →+* L) (hf : Function.Injective f) (g : B →+* L)
    (hg : g.comp (algebraMap R B) = f) : Function.Injective g := by
  obtain ⟨π, hπ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  let θ := algebraMap R B π
  have hθ : Irreducible θ :=
    TauCeti.IsDiscreteValuationRing.irreducible_algebraMap_of_map_maximalIdeal_eq
      (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := B)) hπ
  have hθ' : g θ ≠ 0 := by
    change (g.comp (algebraMap R B)) π ≠ 0
    rw [hg]
    exact fun h0 => hπ.ne_zero (hf (h0.trans (map_zero f).symm))
  apply (injective_iff_map_eq_zero g).mpr
  intro b hb
  by_contra hb'
  obtain ⟨n, w, rfl⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hθ
  rw [map_mul, map_pow] at hb
  exact (mul_ne_zero (w.isUnit.map g).ne_zero (pow_ne_zero _ hθ')) hb

private theorem fieldLift_isLocalHom {L : Type u} [Field L]
    (f : R →+* L) [IsLocalHom f] (g : B →+* L)
    (hg : g.comp (algebraMap R B) = f) : IsLocalHom g := by
  have hle : maximalIdeal B ≤ RingHom.ker g := by
    rw [← Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := B), Ideal.map_le_iff_le_comap]
    intro a ha
    change (g.comp (algebraMap R B)) a = 0
    rw [hg]
    by_contra he
    exact ha (isUnit_of_map_unit f a (isUnit_iff_ne_zero.mpr he))
  refine ⟨fun b hb ↦ ?_⟩
  by_contra he
  exact hb.ne_zero (hle he)

/-- The chosen generic and closed field embeddings lift to one splitting
trait and extend to its fraction and residue fields with the two commuting
triangles. -/
theorem exists_generic_and_residue_lifts_of_etale_trait
    {F K : Type u} [Field F] [IsSepClosed F] [Field K] [IsSepClosed K]
    (j : R →+* F) (hj : Function.Injective j) (s : R →+* K) [IsLocalHom s] :
    ∃ (jB : B →+* F) (sB : B →+* K)
      (jF : FractionRing B →+* F) (sK : ResidueField B →+* K),
      Function.Injective jF ∧ Function.Injective sK ∧ IsLocalHom sB ∧
      jB.comp (algebraMap R B) = j ∧ sB.comp (algebraMap R B) = s ∧
      jF.comp (algebraMap B (FractionRing B)) = jB ∧ sK.comp (residue B) = sB := by
  obtain ⟨jB, hjB⟩ := exists_field_lift_of_etale_trait (B := B) j
  obtain ⟨sB, hsB⟩ := exists_field_lift_of_etale_trait (B := B) s
  have hJ := fieldLift_injective j hj jB hjB
  let : IsLocalHom sB := fieldLift_isLocalHom s sB hsB
  let jF : FractionRing B →+* F := IsFractionRing.lift hJ
  let sK := ResidueField.lift sB
  exact ⟨jB, sB, jF, sK, jF.injective, sK.injective, inferInstance, hjB, hsB,
    RingHom.ext (IsFractionRing.lift_algebraMap hJ), ResidueField.lift_comp_residue sB⟩

end FieldLifts

section Lattice

open WeierstrassCurve WeierstrassCurve.Affine

/-- The integral sections associated with a full marking, indexed by the
constant lattice on the original level. -/
def fullMarkingSections {B : Scheme.{u}} (E : EllObj B)
    (α : (gamma B M).obj (op E)) :
    Multiplicative (ZMod M × ZMod M) →*
      (𝟙_ (Over E.base) ⟶ Over.mk E.curve.structureMap) :=
  (gammaEquiv E α).val

/-- Integral marked sections restrict to any fibre by the same lattice
indices. -/
theorem fullMarkingSections_baseChange {B : Scheme.{u}} {E E' : EllObj B}
    (f : E' ⟶ E) (α : (gamma B M).obj (op E)) :
    fullMarkingSections M E' ((gamma B M).map f.op α) =
      (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total).comp
        (fullMarkingSections M E α) :=
  gammaEquiv_map f α

variable {F : Type u} [Field F]

private abbrev fieldTorsion (V : WeierstrassCurve F) :=
  AddSubgroup.torsionBy V.toAffine.Point (M : ℤ)

variable (V : WeierstrassCurve F) [V.IsElliptic]
    (b : Spec (.of F) ⟶ Spec (.of R))

private abbrev model := EllObj.mk (Spec (.of F)) b V.toEllipticCurveGeom

variable (α : (gamma (Spec (.of R)) M).obj (op (model V b)))

private def markedFieldAffineHom : (ZMod M × ZMod M) →+ V.toAffine.Point :=
  (V.toEllipticCurveGeomPointsMulEquiv.toMonoidHom.comp
    (fullMarkingSections M (model V b) α)).toAdditive

private def markedFieldTorsionHom : (ZMod M × ZMod M) →+ fieldTorsion M V :=
  (markedFieldAffineHom M V b α).codRestrict _ (fun r ↦ by
    have hr : M • r = 0 := by
      ext <;> simp [nsmul_eq_mul]
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, hr, map_zero])

private theorem fieldTorsion_card_le (hF : (M : F) ≠ 0) :
    Nat.card (fieldTorsion M V) ≤ M ^ 2 := by
  let Ω := AlgebraicClosure F
  let f := algebraMap F Ω
  let t : fieldTorsion M V → fieldTorsion M (V.map f) :=
    fun P ↦ ⟨Point.mapAlong f f.injective (P : V.toAffine.Point), by
      change (M : ℤ) • Point.mapAlong f f.injective (P : V.toAffine.Point) = 0
      have hp : (M : ℤ) • (P : V.toAffine.Point) = 0 := P.property
      rw [← Point.mapAlong_zsmul, hp, Point.mapAlong_zero]⟩
  have ht : Function.Injective t := fun a b h ↦
    Subtype.ext (Point.mapAlong_injective f f.injective (congrArg Subtype.val h))
  have hΩ : (M : Ω) ≠ 0 := by simpa only [map_natCast] using (_root_.map_ne_zero f).mpr hF
  have hcard : Nat.card (fieldTorsion M (V.map f)) = M ^ 2 := by
    simpa only [Int.natAbs_natCast] using
      (V.map f).natCard_torsionBy (n := (M : ℤ)) (by exact_mod_cast hΩ)
  let : Finite (fieldTorsion M (V.map f)) := Nat.finite_of_card_ne_zero
    (hcard ▸ pow_ne_zero 2 (NeZero.ne M))
  exact (Nat.card_le_card_of_injective t ht).trans_eq hcard

/-- Over any field, a tame full marking gives an enumeration of all rational
torsion by the same lattice. In particular it works over the fraction field
of the splitting trait, before passing to a separable closure. -/
def markedFieldTorsionEquiv (hF : (M : F) ≠ 0) :
    (ZMod M × ZMod M) ≃+ fieldTorsion M V := by
  let t := markedFieldTorsionHom M V b α
  have hm := (gammaEquiv (model V b) α).property
  have hh := (V.toEllipticCurveGeom.isDrinfeldBasis_iff_injective hF).mp hm
  have hi : Function.Injective t := by
    intro x y he
    apply Multiplicative.ofAdd.injective
    apply hh
    apply V.toEllipticCurveGeomPointsMulEquiv.injective
    exact congrArg Multiplicative.ofAdd (congrArg Subtype.val he)
  let : Finite (fieldTorsion M V) := V.finite_torsionBy (by exact_mod_cast NeZero.ne M)
  have hc : Nat.card (ZMod M × ZMod M) = M ^ 2 := by
    rw [Nat.card_prod, Nat.card_zmod, pow_two]
  have hs : Function.Surjective t := by
    apply (Nat.bijective_iff_injective_and_card t).mpr ⟨hi, ?_⟩ |>.2
    exact (Nat.card_le_card_of_injective t hi).antisymm
      ((fieldTorsion_card_le M V hF).trans_eq hc.symm)
  exact AddEquiv.ofBijective t ⟨hi, hs⟩

/-- The enumeration uses exactly the points of the given marked sections. -/
theorem markedFieldTorsionEquiv_apply_coe (hF : (M : F) ≠ 0)
    (r : ZMod M × ZMod M) :
    (markedFieldTorsionEquiv M V b α hF r : V.toAffine.Point) =
      (V.toEllipticCurveGeomPointsMulEquiv
        (fullMarkingSections M (model V b) α (Multiplicative.ofAdd r))).toAdd :=
  rfl

include b α in
/-- A field-valued full marking enumerates precisely as many rational tame
torsion points as there are geometric ones. -/
theorem card_torsion_of_fullMarking (hF : (M : F) ≠ 0) :
    Nat.card (fieldTorsion M V) = M ^ 2 := by
  rw [← Nat.card_congr (markedFieldTorsionEquiv M V b α hF).toEquiv,
    Nat.card_prod, Nat.card_zmod, pow_two]

/-- Every rational point killed by `N` has an `N`-division point in the
rational square-level marking lattice. When the marking is the restriction
of an integral marking, this index also specifies an integral section. -/
theorem exists_division_index_of_squareMarking (N : ℕ) [NeZero N] [NeZero (N * N)]
    (a : (gamma (Spec (.of R)) (N * N)).obj (op (model V b)))
    (hF : ((N * N : ℕ) : F) ≠ 0) (Q : V.toAffine.Point) (hQ : N • Q = 0) :
    ∃ r : ZMod (N * N) × ZMod (N * N),
      N • (markedFieldTorsionEquiv (N * N) V b a hF r : V.toAffine.Point) = Q := by
  let e := markedFieldTorsionEquiv (N * N) V b a hF
  let P : fieldTorsion (N * N) V := ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [mul_nsmul, hQ, nsmul_zero])⟩
  have hP : N • P = 0 := Subtype.ext hQ
  let q := e.symm P
  have hq : N • q = 0 := by
    change N • e.symm P = 0
    rw [← map_nsmul, hP, map_zero]
  have hq₁ : (N : ZMod (N * N)) * q.1 = 0 := by
    have H := congrArg Prod.fst hq
    change N • q.1 = 0 at H
    simpa only [nsmul_eq_mul] using H
  have hq₂ : (N : ZMod (N * N)) * q.2 = 0 := by
    have H := congrArg Prod.snd hq
    change N • q.2 = 0 at H
    simpa only [nsmul_eq_mul] using H
  obtain ⟨r₁, hr₁⟩ := (ZMod.natCast_mul_eq_zero_iff_exists_eq_mul
    (show N * N = N * N from rfl) (NeZero.ne N)).mp hq₁
  obtain ⟨r₂, hr₂⟩ := (ZMod.natCast_mul_eq_zero_iff_exists_eq_mul
    (show N * N = N * N from rfl) (NeZero.ne N)).mp hq₂
  let r : ZMod (N * N) × ZMod (N * N) := (r₁, r₂)
  have hr : N • r = q := by
    apply Prod.ext
    · change N • (r₁ : ZMod (N * N)) = q.1
      simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using hr₁.symm
    · change N • (r₂ : ZMod (N * N)) = q.2
      simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using hr₂.symm
  have H : N • e r = P := by
    rw [← map_nsmul, hr]
    exact e.apply_symm_apply P
  exact ⟨r, congrArg Subtype.val H⟩

/-- Sections of the elliptic family that agree after a dominant base change
were already equal on the reduced base. -/
theorem pointsPullback_injective_of_dominant {B : Scheme.{u}} {E E' : EllObj B}
    (f : E' ⟶ E) [IsReduced E.base] [IsDominant f.base] :
    Function.Injective (EllipticCurveGeom.pointsPullback f.isPullback f.zero_total) := by
  intro P Q h
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated (X := E.base) E.curve.structureMap
    ((Over.w P).trans (Over.w Q).symm) f.base
  rw [← EllipticCurveGeom.pointsPullback_left_comp f.isPullback f.zero_total P,
    ← EllipticCurveGeom.pointsPullback_left_comp f.isPullback f.zero_total Q, h]

/-- A square-level full marking over a domain gives an integral section
dividing any given integral `N`-torsion section by `N`. The chosen lattice
index comes from the actual rational division point on the fraction field. -/
theorem exists_integral_division_index_of_squareMarking {A : Type u} [CommRing A] [IsDomain A]
    (V : WeierstrassCurve A) [V.IsElliptic] (N : ℕ) [NeZero N] [NeZero (N * N)]
    (hN : IsUnit (N : A))
    (α : (gamma (Spec (.of A)) (N * N)).obj (op (localModel V)))
    (Q : 𝟙_ (Over (Spec (.of A))) ⟶ Over.mk V.toEllipticCurveGeom.structureMap)
    (hQ : Q ^ N = 1) :
    ∃ r : ZMod (N * N) × ZMod (N * N),
      (fullMarkingSections (N * N) (localModel V) α (Multiplicative.ofAdd r)) ^ N = Q := by
  let F := FractionRing A
  let : DecidableEq F := Classical.decEq F
  let f := algebraMap A F
  let V' := V.map f
  let : V'.IsElliptic := WeierstrassCurve.instIsEllipticMap V f
  let c := splitSectionModelHom V f
  let q := EllipticCurveGeom.pointsPullback c.isPullback c.zero_total
  let a := (gamma (Spec (.of A)) (N * N)).map c.op α
  let b := Spec.map (CommRingCat.ofHom f)
  let e := V'.toEllipticCurveGeomPointsMulEquiv
  let Q' := (e (q Q)).toAdd
  have hQ' : N • Q' = 0 := by
    apply Multiplicative.ofAdd.injective
    change e (q Q) ^ N = 1
    rw [← map_pow, ← map_pow, hQ, map_one, map_one]
  have hF : ((N * N : ℕ) : F) ≠ 0 := by
    have H : (N : F) ≠ 0 := by simpa only [map_natCast] using (hN.map f).ne_zero
    simpa only [Nat.cast_mul] using mul_ne_zero H H
  obtain ⟨r, hr⟩ := exists_division_index_of_squareMarking V' b N a hF Q' hQ'
  let S := fullMarkingSections (N * N) (localModel V) α (Multiplicative.ofAdd r)
  have he : (markedFieldTorsionEquiv (N * N) V' b a hF r : V'.toAffine.Point) =
      (e (q S)).toAdd := by
    rw [markedFieldTorsionEquiv_apply_coe, fullMarkingSections_baseChange]
    rfl
  have hlocal : q (S ^ N) = q Q := by
    apply e.injective
    rw [map_pow, map_pow]
    apply Multiplicative.toAdd.injective
    change N • (e (q S)).toAdd = Q'
    rwa [← he]
  let : IsDominant c.base := ⟨RingHom.denseRange_comap_of_injective f (IsFractionRing.injective A F)⟩
  let : IsReduced (localModel V).base := inferInstanceAs (IsReduced (Spec (.of A)))
  exact ⟨r, pointsPullback_injective_of_dominant c hlocal⟩

/-- The integral section identity gives the same division index after every
base change, in particular on both the geometric generic and special fibres. -/
theorem division_index_specializes {B : Scheme.{u}} {E E' : EllObj B} (f : E' ⟶ E)
    (N : ℕ) (α : (gamma B M).obj (op E)) (r : ZMod M × ZMod M)
    (Q : 𝟙_ (Over E.base) ⟶ Over.mk E.curve.structureMap)
    (h : (fullMarkingSections M E α (Multiplicative.ofAdd r)) ^ N = Q) :
    (fullMarkingSections M E' ((gamma B M).map f.op α) (Multiplicative.ofAdd r)) ^ N =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total Q := by
  rw [fullMarkingSections_baseChange, MonoidHom.comp_apply, ← map_pow, h]

end Lattice

#print axioms splittingMarkCover_etale
#print axioms exists_splitMarking_over_etale_trait
#print axioms exists_generic_and_residue_lifts_of_etale_trait
#print axioms markedFieldTorsionEquiv_apply_coe
#print axioms card_torsion_of_fullMarking
#print axioms exists_division_index_of_squareMarking
#print axioms exists_integral_division_index_of_squareMarking
#print axioms division_index_specializes

end
end IgusaPrescribedPairing
