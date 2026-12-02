import IgusaLevelFourComponent
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Extending the generic Drinfeld basis on a normal affine test family -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry
open IgusaPrincipalMass

namespace IgusaLevelFour
noncomputable section

universe u

private theorem finiteRing_lift {A C F : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing C] [Field F] [Algebra A F] [IsFractionRing A F]
    (a : A →+* C) (ha : a.Finite) (b : C →+* F) (hb : b.comp a = algebraMap A F) :
    ∃ c : C →+* A, (algebraMap A F).comp c = b ∧ c.comp a = RingHom.id A := by
  let : Algebra A C := a.toAlgebra
  have : Module.Finite A C := ha
  let b' : C →ₐ[A] F := ⟨b, fun x ↦ DFunLike.congr_fun hb x⟩
  have h (x : C) : ∃ y : A, algebraMap A F y = b x :=
    IsIntegrallyClosed.algebraMap_eq_of_integral
      ((Algebra.IsIntegral.isIntegral (R := A) x).map b')
  choose c hc using h
  have hinj := IsFractionRing.injective A F
  let c' : C →+* A :=
    { toFun := c
      map_one' := hinj (by rw [hc, map_one, map_one])
      map_mul' x y := hinj (by rw [hc, map_mul, map_mul, hc, hc])
      map_zero' := hinj (by rw [hc, map_zero, map_zero])
      map_add' x y := hinj (by rw [hc, map_add, map_add, hc, hc]) }
  refine ⟨c', RingHom.ext hc, RingHom.ext fun x ↦ hinj ?_⟩
  exact (hc (a x)).trans (DFunLike.congr_fun hb x)

/-- A rational section of a finite morphism over a normal affine domain extends
over the whole domain. -/
theorem exists_section_of_finite {A F : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field F] [Algebra A F] [IsFractionRing A F]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [IsFinite f]
    (g : Spec (.of F) ⟶ Y)
    (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A F))) :
    ∃ h : Spec (.of A) ⟶ Y, h ≫ f = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ h = g := by
  let : IsAffine Y := isAffine_of_isAffineHom f
  let a := (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop
  let b := g.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom
  have ha : a.hom.Finite :=
    f.finite_appTop.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2)
  have hab : a ≫ b = CommRingCat.ofHom (algebraMap A F) := by
    change (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ g.appTop ≫ (Scheme.ΓSpecIso _).hom = _
    rw [← Scheme.Hom.comp_appTop_assoc, hg, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  obtain ⟨c, hcb, hca⟩ := finiteRing_lift a.hom ha b.hom (congrArg CommRingCat.Hom.hom hab)
  let c' : Γ(Y,⊤) ⟶ CommRingCat.of A := CommRingCat.ofHom c
  have hc' : c' ≫ CommRingCat.ofHom (algebraMap A F) = b := CommRingCat.hom_ext hcb
  have ha' : a ≫ c' = 𝟙 (CommRingCat.of A) := CommRingCat.hom_ext hca
  have hf : Y.toSpecΓ ≫ Spec.map a = f := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hg' : g ≫ Y.toSpecΓ = Spec.map b := by
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  refine ⟨Spec.map c' ≫ Y.isoSpec.inv, ?_, ?_⟩
  · rw [← hf, Category.assoc, ← Scheme.isoSpec_hom, Iso.inv_hom_id_assoc,
      ← Spec.map_comp, ha', Spec.map_id]
  · rw [← cancel_mono Y.isoSpec.hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← Spec.map_comp, hc']
    exact hg'.symm

/-- The basis scheme of a fixed family is finite étale when the level is invertible
on the ground field. -/
theorem marking_finite_etale {K : Type u} [Field K] (N : ℕ) [NeZero N]
    (hN : (N : K) ≠ 0) (X : EllObj (Spec (.of K))) :
    IsFinite (X.drinfeldBasisScheme N).hom ∧ Etale (X.drinfeldBasisScheme N).hom := by
  refine ⟨EllObj.isFinite_drinfeldBasisScheme_hom X N, ?_⟩
  exact ((ModuliProblem.gammaRelRepData _ N).hasProperty_iff).mp
    (ModuliProblem.hasProperty_etale_gammaRelRepData _ N
      (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN)) X

/-- Extend an actual generic full-level marking, using the finite Drinfeld-basis
scheme of a fixed elliptic family. -/
theorem exists_marking_extension {B : Scheme.{u}} {A F : Type u}
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field F]
    [Algebra A F] [IsFractionRing A F]
    {X Xη : EllObj B} (hA : X.base = Spec (.of A))
    (hF : Xη.base = Spec (.of F)) (g : Xη ⟶ X)
    (hg : g.base = eqToHom hF ≫ Spec.map (CommRingCat.ofHom (algebraMap A F)) ≫ eqToHom hA.symm)
    (N : ℕ) [NeZero N] (α : (ModuliProblem.gamma B N).obj (op Xη)) :
    ∃ β : (ModuliProblem.gamma B N).obj (op X),
      (ModuliProblem.gamma B N).map g.op β = α := by
  let P := ModuliProblem.gamma B N
  let Tη := Over.mk g.base
  let T := Over.mk (𝟙 X.base)
  let k : Tη ⟶ T := Over.homMk g.base (Category.comp_id _)
  let V := X.drinfeldBasisScheme N
  let eη := ModuliProblem.gammaBaseChangeEquiv (N := N) X Tη
  let e := ModuliProblem.gammaBaseChangeEquiv (N := N) X T
  let t := X.baseChangeFunctorHom T
  let : IsIso t := (EllObj.isIso_iff_isIso_base _ t).2 (IsIso.id X.base)
  let i := (EllObj.isoBaseChange g).hom
  let α' := P.map (EllObj.isoBaseChange g).inv.op α
  let vη : Tη ⟶ V := eη α'
  let : IsFinite V.hom := EllObj.isFinite_drinfeldBasisScheme_hom X N
  let f := V.hom ≫ eqToHom hA
  let w := eqToHom hF.symm ≫ vη.left
  have hw : w ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A F)) := by
    dsimp [w, f]
    rw [Category.assoc, ← Category.assoc vη.left, Over.w vη]
    change eqToHom hF.symm ≫ g.base ≫ eqToHom hA = _
    simp [hg]
  obtain ⟨s, hs, hη⟩ := exists_section_of_finite f w hw
  have hs' : eqToHom hA ≫ s ≫ V.hom = 𝟙 _ := by
    rw [← cancel_mono (eqToHom hA), Category.assoc, Category.assoc, show V.hom ≫ eqToHom hA = f from rfl, hs]
    simp
  let v : T ⟶ V := Over.homMk (eqToHom hA ≫ s) (by change (eqToHom hA ≫ s) ≫ V.hom = 𝟙 X.base; simpa only [Category.assoc] using hs')
  have hv : k ≫ v = vη := by
    apply Over.OverMorphism.ext
    change g.base ≫ eqToHom hA ≫ s = vη.left
    rw [hg]
    simpa [Category.assoc, w] using congrArg (eqToHom hF ≫ ·) hη
  let β := P.map (inv t).op (e.symm v)
  refine ⟨β, ?_⟩
  have hr : P.map (X.baseChangeFunctor.map k).op (e.symm v) = α' := by
    apply eη.injective
    rw [show eη (P.map (X.baseChangeFunctor.map k).op (e.symm v)) =
      k ≫ e (e.symm v) from ModuliProblem.gammaBaseChangeEquiv_map X k _,
      Equiv.apply_symm_apply, hv]
  have hcomp : i ≫ X.baseChangeFunctor.map k = g ≫ inv t := by
    rw [← cancel_mono t, Category.assoc, EllObj.baseChangeFunctor_map_baseChangeFunctorHom]
    simp [i]
  change P.map g.op (P.map (inv t).op (e.symm v)) = α
  rw [← Functor.map_comp_apply, ← op_comp, ← hcomp, op_comp, Functor.map_comp_apply, hr]
  change P.map i.op (P.map (EllObj.isoBaseChange g).inv.op α) = α
  rw [← Functor.map_comp_apply, ← op_comp, show i ≫ (EllObj.isoBaseChange g).inv = 𝟙 _ from
    (EllObj.isoBaseChange g).hom_inv_id, op_id, Functor.map_id_apply]

#print axioms exists_section_of_finite
#print axioms marking_finite_etale
#print axioms exists_marking_extension

end
end IgusaLevelFour
