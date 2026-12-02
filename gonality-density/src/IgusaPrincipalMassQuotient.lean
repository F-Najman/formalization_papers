import IgusaPrincipalMassLevel
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Quotient
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.RingTheory.Henselian.Strict
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Supersingular

/-!
# An actual full-level modular scheme for Lemma 7.2

An auxiliary prime-to-characteristic rigidifier yields Tau Ceti's double quotient.
Its geometric-point relation identifies two structures exactly when the corresponding
elliptic curves with level are isomorphic over the field.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry NajmanSupersingular
open scoped MatrixGroups

namespace IgusaPrincipalMass

noncomputable section

universe u

variable {K : Type u} [Field K]

private abbrev Base (K : Type u) [Field K] := Spec (.of K)

/-- A finite étale surjective rigidifying problem with an affine universal family. -/
structure Rigidifier (B : Scheme.{u}) where
  problem : ModuliProblem B
  family : EllObj B
  represents : problem.RepresentableBy family
  affine : IsAffine family.base
  smooth : SmoothOfRelativeDimension 1 family.structureMap
  relRep : problem.RelRepData
  finite : relRep.HasProperty @IsFinite
  etale : relRep.HasProperty @Etale
  surjective : relRep.HasProperty @Surjective

private def cyclicRigidifier (m : ℕ) [NeZero m] (hm₄ : 4 ≤ m) (hm : (m : K) ≠ 0) :
    Rigidifier (Base K) where
  problem := ModuliProblem.gammaOneNaive (Base K) m
  family := EllObj.yOne (Base K) m
  represents := ModuliProblem.gammaOneNaiveRepresentableBy hm₄
  affine := by
    have := EllObj.isAffineHom_yOne_structureMap (Base K) m
      (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hm)
    exact isAffine_of_isAffineHom (EllObj.yOne (Base K) m).structureMap
  smooth := EllObj.smoothOfRelativeDimension_one_yOne_structureMap (Base K) m
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hm) hm₄
  relRep := ModuliProblem.gammaOneNaiveRelRepData
  finite := ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hm)
  etale := ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hm)
  surjective := ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hm)

/-- Use a point of exact order four where four is invertible, and order five otherwise. -/
def principalRigidifier (K : Type u) [Field K] : Rigidifier (Base K) := by
  classical
  by_cases h4 : (4 : K) = 0
  · exact cyclicRigidifier 5 (by decide)
      (fun h5 ↦ one_ne_zero (show (1 : K) = 0 by linear_combination h5 - h4))
  · exact cyclicRigidifier 4 (by decide) h4

variable (K) (N : ℕ) [NeZero N]

private abbrev P := ModuliProblem.gamma (Base K) N
private abbrev δ := principalRigidifier K
private abbrev D := (δ K).relRep
private abbrev gammaData := ModuliProblem.gammaRelRepData (Base K) N
private abbrev V := (δ K).family.baseChangeFunctor.obj ((gammaData K N).rep (δ K).family)
private abbrev R := (gammaData K N).tensorRepresentableBy (δ K).represents

private instance affine_V : IsAffine (V K N).base := by
  let : IsAffine (δ K).family.base := (δ K).affine
  let : IsFinite ((gammaData K N).rep (δ K).family).hom :=
    ((gammaData K N).hasProperty_iff).mp (ModuliProblem.hasProperty_isFinite_gammaRelRepData _ _) _
  change IsAffine ((gammaData K N).rep (δ K).family).left
  exact isAffine_of_isAffineHom ((gammaData K N).rep (δ K).family).hom

private instance finite_D_V : IsFinite ((D K).rep (V K N)).hom :=
  ((D K).hasProperty_iff).mp (δ K).finite _

private instance etale_D (X : EllObj (Base K)) : Etale ((D K).rep X).hom :=
  ((D K).hasProperty_iff).mp (δ K).etale _

private theorem Dflat : (D K).HasProperty @Flat := ((D K).hasProperty_iff).mpr fun X ↦ by
  let := etale_D K X
  infer_instance

private theorem Dlfp : (D K).HasProperty @LocallyOfFinitePresentation :=
  ((D K).hasProperty_iff).mpr fun X ↦ by
    let := etale_D K X
    infer_instance

/-- The actual Tau Ceti affine quotient of full level structures by changes of auxiliary
rigidifier. -/
abbrev fullLevelScheme : Scheme.{u} := (D K).doubleQuotient (R K N)

private theorem rigidGamma (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) : (P K N).IsRigid :=
  ModuliProblem.isRigid_gamma _ N
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) hlevel

/-- The full-level quotient as a scheme over the field. -/
def fullLevelSchemeOver (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) : Over (Base K) :=
  Over.mk ((D K).doubleQuotientStructureMap (R K N) (rigidGamma K N hN hlevel))

/-- The actual full-level modular curve is affine. -/
instance fullLevelScheme_isAffine : IsAffine (fullLevelScheme K N) :=
  inferInstance

/-- The full-level modular scheme is a smooth curve over the ground field where the level
is invertible and at least three. -/
theorem fullLevelScheme_smooth (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N) :
    SmoothOfRelativeDimension 1 (fullLevelSchemeOver K N hN hlevel).hom := by
  let f := ((gammaData K N).rep (δ K).family).hom
  have hf : Etale f :=
    ((gammaData K N).hasProperty_iff).mp (ModuliProblem.hasProperty_etale_gammaRelRepData
      (Base K) N (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN)) _
  have : SmoothOfRelativeDimension 0 f := by
    rw [← Etale.eq_smoothOfRelativeDimension_zero]
    exact hf
  have := (δ K).smooth
  have hV : SmoothOfRelativeDimension 1 (V K N).structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (f ≫ (δ K).family.structureMap))
  let hP := rigidGamma K N hN hlevel
  let π := (D K).doubleQuotientπ (R K N)
  let m := (D K).doubleQuotientStructureMap (R K N) hP
  have hπ : Etale π := (D K).doubleQuotientπ_mem (R K N) hP (W := @Etale) (etale_D K _)
  have : SmoothOfRelativeDimension 0 π := by
    rw [← Etale.eq_smoothOfRelativeDimension_zero]
    exact hπ
  have : Surjective π := (D K).surjective_doubleQuotientπ (R K N) hP
  have hcomp : SmoothOfRelativeDimension 1 (π ≫ m) :=
    ((D K).doubleQuotientπ_doubleQuotientStructureMap (R K N) hP).symm ▸ hV
  have := SmoothOfRelativeDimension.smooth 1 (π ≫ m)
  have := LocallyOfFinitePresentation.of_comp_surjective π m
  exact SmoothOfRelativeDimension.of_comp_surjective (m := 0) π m

variable {K} {N}

/-- The geometric point associated with a full-level structure on an elliptic curve over the
field is its classifying point on the actual moduli scheme of full-level structures. -/
def classifyFullLevel {X : EllObj (Base K)} (α : (P K N).obj (op X)) :
    X.base ⟶ fullLevelScheme K N :=
  (D K).toDoubleQuotient (R K N) (Dflat K) (Dlfp K) (δ K).surjective α

theorem classifyFullLevel_map {X Y : EllObj (Base K)} (f : X ⟶ Y)
    (β : (P K N).obj (op Y)) :
    classifyFullLevel ((P K N).map f.op β) = f.base ≫ classifyFullLevel β :=
  (D K).toDoubleQuotient_map (R K N) (Dflat K) (Dlfp K) (δ K).surjective f β

/-- The classifying map of a geometric elliptic curve is a point over the field. -/
theorem classifyFullLevel_comp_structure (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    {X : EllObj (Base K)} (α : (P K N).obj (op X)) :
    classifyFullLevel α ≫ (fullLevelSchemeOver K N hN hlevel).hom = X.structureMap :=
  (D K).toDoubleQuotient_doubleQuotientStructureMap (R K N) (Dflat K) (Dlfp K)
    (δ K).surjective (rigidGamma K N hN hlevel) α

private theorem classifyFullLevel_of_lift (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    {S : Scheme.{u}} (k : S ⟶ Base K) (y : S ⟶ fullLevelScheme K N)
    (hy : y ≫ (fullLevelSchemeOver K N hN hlevel).hom = k)
    (x : S ⟶ (V K N).base) (hx : x ≫ (D K).doubleQuotientπ (R K N) = y) :
    ∃ (E : EllipticCurveGeom S)
      (α : (P K N).obj (op ⟨S, k, E⟩)), classifyFullLevel α = y := by
  let π := (D K).doubleQuotientπ (R K N)
  let m := (D K).doubleQuotientStructureMap (R K N) (rigidGamma K N hN hlevel)
  have hy' : y ≫ m = k := hy
  have hxOver : x ≫ (V K N).structureMap = k := by
    calc
      _ = x ≫ π ≫ m := congrArg (x ≫ ·)
        ((D K).doubleQuotientπ_doubleQuotientStructureMap (R K N)
          (rigidGamma K N hN hlevel)).symm
      _ = (x ≫ π) ≫ m := (Category.assoc _ _ _).symm
      _ = _ := (congrArg (· ≫ m) hx).trans hy'
  let g : Over.mk k ⟶ (EllObj.forget (Base K)).obj (V K N) := Over.homMk x hxOver
  let X := (V K N).baseChange g
  let f := (V K N).baseChangeHom g
  let α := ((R K N).homEquiv f).1
  refine ⟨X.curve, α, ?_⟩
  exact ((D K).toDoubleQuotient_fst_homEquiv (R K N) (Dflat K) (Dlfp K)
    (δ K).surjective f).trans hx

/-- Every geometric point of the full-level quotient comes from an elliptic curve over the
field together with a full-level structure. -/
theorem classifyFullLevel_surjective [IsAlgClosed K] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (y : Base K ⟶ fullLevelScheme K N)
    (hy : y ≫ (fullLevelSchemeOver K N hN hlevel).hom = 𝟙 _) :
    ∃ (E : EllipticCurveGeom (Base K))
      (α : (P K N).obj (op ⟨Base K, 𝟙 _, E⟩)), classifyFullLevel α = y := by
  let π := (D K).doubleQuotientπ (R K N)
  have := (D K).isFinite_doubleQuotientπ (R K N) (rigidGamma K N hN hlevel)
  have := (D K).surjective_doubleQuotientπ (R K N) (rigidGamma K N hN hlevel)
  obtain ⟨x, hx⟩ := (π.exists_comp_eq_iff_mem_range y).mpr (π.surjective _)
  exact classifyFullLevel_of_lift hN hlevel (𝟙 _) y hy x hx

private theorem nonempty_aux_of_section (X : EllObj (Base K)) {S : Scheme.{u}}
    (p : S ⟶ X.base) [IsIso p] (q : S ⟶ ((D K).rep X).left)
    (hq : q ≫ ((D K).rep X).hom = p) : Nonempty ((δ K).problem.obj (op X)) := by
  let k : Over.mk p ⟶ (D K).rep X := Over.homMk q hq
  let l := X.baseChangeFunctor.map k
  let g := X.baseChangeFunctorHom (Over.mk p)
  have hg : IsIso g := (EllObj.isIso_iff_isIso_base _ _).mpr (inferInstanceAs (IsIso p))
  let a := (D K).universal X
  exact ⟨(δ K).problem.map (inv g).op ((δ K).problem.map l.op a)⟩

private theorem exists_section_of_finite_etale_strictlyHenselian
    (T : CommRingCat.{u}) [IsStrictlyHenselianLocalRing T] {U : Scheme.{u}}
    (f : U ⟶ Spec T) [IsFinite f] [Etale f] [Surjective f] :
    ∃ g : Spec T ⟶ U, g ≫ f = 𝟙 _ := by
  have : IsAffine U := isAffine_of_isAffineHom f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (U.isoSpec.inv ≫ f)
  have hEt : Etale (Spec.map φ) := hφ.symm ▸
    inferInstanceAs (Etale (U.isoSpec.inv ≫ f))
  let : Algebra T Γ(U, ⊤) := φ.hom.toAlgebra
  have : Algebra.Etale T Γ(U, ⊤) :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 hEt)
  obtain ⟨x, hx⟩ := f.surjective (IsLocalRing.closedPoint T)
  let q := U.isoSpec.hom x
  have hx' : U.isoSpec.inv (U.isoSpec.hom x) = x :=
    congrArg (fun e : U ⟶ U ↦ e x) U.isoSpec.hom_inv_id
  have hq : (Spec.map φ) q = IsLocalRing.closedPoint T := by
    rw [hφ]
    exact (congrArg f hx').trans hx
  have hq' : q.asIdeal.comap (algebraMap T Γ(U, ⊤)) = IsLocalRing.maximalIdeal T :=
    congrArg PrimeSpectrum.asIdeal hq
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨s, -, -⟩ := IsStrictlyHenselianLocalRing.existsUnique_algHom_comap_maximalIdeal_of_etale
    q.asIdeal hq'
  let ψ := CommRingCat.ofHom s.toRingHom
  have hψ : φ ≫ ψ = 𝟙 T := CommRingCat.hom_ext (RingHom.ext s.commutes)
  refine ⟨Spec.map ψ ≫ U.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp, hψ, Spec.map_id]

/-- A point of the full-level modular scheme over a strictly henselian local ring comes
from an elliptic curve with its full-level basis over that ring. -/
theorem classifyFullLevel_surjective_strictlyHenselian (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    {T : Type u} [CommRing T] [IsStrictlyHenselianLocalRing T]
    (k : Spec (.of T) ⟶ Base K) (y : Spec (.of T) ⟶ fullLevelScheme K N)
    (hy : y ≫ (fullLevelSchemeOver K N hN hlevel).hom = k) :
    ∃ (E : EllipticCurveGeom (Spec (.of T)))
      (α : (P K N).obj (op ⟨Spec (.of T), k, E⟩)), classifyFullLevel α = y := by
  let hP := rigidGamma K N hN hlevel
  let π := (D K).doubleQuotientπ (R K N)
  have : IsFinite π := (D K).isFinite_doubleQuotientπ (R K N) hP
  have : Etale π := (D K).doubleQuotientπ_mem (R K N) hP (W := @Etale) (etale_D K _)
  have : Surjective π := (D K).surjective_doubleQuotientπ (R K N) hP
  obtain ⟨q, hq⟩ := exists_section_of_finite_etale_strictlyHenselian (.of T) (pullback.snd π y)
  let x := q ≫ pullback.fst π y
  have hx : x ≫ π = y := by
    change (q ≫ pullback.fst π y) ≫ π = y
    rw [Category.assoc, pullback.condition, ← Category.assoc, hq, Category.id_comp]
  exact classifyFullLevel_of_lift hN hlevel k y hy x hx

private theorem nonempty_aux_strictlyHenselian {T : Type u} [CommRing T]
    [IsStrictlyHenselianLocalRing T] (X : EllObj (Base K)) (hbase : X.base = Spec (.of T)) :
    Nonempty ((δ K).problem.obj (op X)) := by
  let p : Spec (.of T) ⟶ X.base := eqToHom hbase.symm
  let m := ((D K).rep X).hom
  let f : ((D K).rep X).left ⟶ Spec (.of T) := m ≫ eqToHom hbase
  have : IsFinite m := ((D K).hasProperty_iff).mp (δ K).finite _
  have : Etale m := etale_D K X
  have : Surjective m := ((D K).hasProperty_iff).mp (δ K).surjective _
  have : IsFinite f := inferInstanceAs (IsFinite (m ≫ eqToHom hbase))
  have : Etale f := inferInstanceAs (Etale (m ≫ eqToHom hbase))
  have : Surjective f := inferInstanceAs (Surjective (m ≫ eqToHom hbase))
  obtain ⟨q, hq⟩ := exists_section_of_finite_etale_strictlyHenselian (.of T) f
  have hq' : q ≫ m = p := by
    apply (cancel_mono (eqToHom hbase)).mp
    rw [Category.assoc]
    exact hq.trans (eqToHom_trans hbase.symm hbase).symm
  exact nonempty_aux_of_section X p q hq'

/-- Every elliptic curve over an algebraically closed field acquires an auxiliary
rigidification over the same field. -/
private theorem nonempty_aux [IsAlgClosed K] (X : EllObj (Base K))
    (hbase : X.base = Base K) : Nonempty ((δ K).problem.obj (op X)) := by
  let f := ((D K).rep X).hom
  let : LocallyOfFiniteType f := by
    let := etale_D K X
    infer_instance
  let : Surjective f := ((D K).hasProperty_iff).mp (δ K).surjective _
  let p : Base K ⟶ X.base := eqToHom hbase.symm
  obtain ⟨q, hq⟩ := (f.exists_comp_eq_iff_mem_range p).mpr (f.surjective _)
  exact nonempty_aux_of_section X p q hq

/-- The quotient kernel-pair criterion for two elliptic curves equipped with auxiliary
levels. The morphism of their bases is arbitrary. -/
theorem classifyFullLevel_eq_iff_of_aux (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    {X Y : EllObj (Base K)} (dα : (δ K).problem.obj (op X)) (dβ : (δ K).problem.obj (op Y))
    (α : (P K N).obj (op X)) (β : (P K N).obj (op Y)) (e : X.base ⟶ Y.base) :
    classifyFullLevel α = e ≫ classifyFullLevel β ↔
      ∃ σ : X ⟶ Y, σ.base = e ∧ (P K N).map σ.op β = α := by
  let a := (R K N).homEquiv.symm (α, dα)
  let b := (R K N).homEquiv.symm (β, dβ)
  have ha : ((R K N).homEquiv a).1 = α :=
    congrArg Prod.fst ((R K N).homEquiv.apply_symm_apply _)
  have hb : ((R K N).homEquiv b).1 = β :=
    congrArg Prod.fst ((R K N).homEquiv.apply_symm_apply _)
  have ha' : classifyFullLevel α = a.base ≫ (D K).doubleQuotientπ (R K N) := by
    rw [← ha]
    exact (D K).toDoubleQuotient_fst_homEquiv _ _ _ _ _
  have hb' : classifyFullLevel β = b.base ≫ (D K).doubleQuotientπ (R K N) := by
    rw [← hb]
    exact (D K).toDoubleQuotient_fst_homEquiv _ _ _ _ _
  rw [ha', hb']
  simpa only [ha, hb] using (D K).base_comp_doubleQuotientπ_eq_iff (R K N)
    (rigidGamma K N hN hlevel) a b e

/-- Two full levels on geometric elliptic curves have the same point on the actual
quotient exactly when an isomorphism over the field carries one structure to the other. -/
theorem classifyFullLevel_eq_iff [IsAlgClosed K] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    {X Y : EllObj (Base K)} (hx : X.base = Base K) (hy : Y.base = Base K)
    (α : (P K N).obj (op X)) (β : (P K N).obj (op Y)) (e : X.base ⟶ Y.base) :
    classifyFullLevel α = e ≫ classifyFullLevel β ↔
      ∃ σ : X ⟶ Y, σ.base = e ∧ (P K N).map σ.op β = α := by
  obtain ⟨dα⟩ := nonempty_aux X hx
  obtain ⟨dβ⟩ := nonempty_aux Y hy
  exact classifyFullLevel_eq_iff_of_aux hN hlevel dα dβ α β e

/-- The same kernel-pair criterion for test families over strictly henselian local spectra. -/
theorem classifyFullLevel_eq_iff_strictlyHenselian (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    {S T : Type u} [CommRing S] [CommRing T]
    [IsStrictlyHenselianLocalRing S] [IsStrictlyHenselianLocalRing T]
    {X Y : EllObj (Base K)} (hx : X.base = Spec (.of S)) (hy : Y.base = Spec (.of T))
    (α : (P K N).obj (op X)) (β : (P K N).obj (op Y)) (e : X.base ⟶ Y.base) :
    classifyFullLevel α = e ≫ classifyFullLevel β ↔
      ∃ σ : X ⟶ Y, σ.base = e ∧ (P K N).map σ.op β = α := by
  obtain ⟨dα⟩ := nonempty_aux_strictlyHenselian X hx
  obtain ⟨dβ⟩ := nonempty_aux_strictlyHenselian Y hy
  exact classifyFullLevel_eq_iff_of_aux hN hlevel dα dβ α β e

#print axioms fullLevelScheme_smooth
#print axioms classifyFullLevel_eq_iff_strictlyHenselian
#print axioms classifyFullLevel_surjective_strictlyHenselian

end

end IgusaPrincipalMass
