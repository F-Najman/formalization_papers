import Theorem13bLocalReduction
import Theorem13bOpenFibres
import AffineReductionSections
import TauCeti.AlgebraicGeometry.Geometrically.Reduced

/-! # Reducedness of the arithmetic noncuspidal special fibre -/

open AlgebraicGeometry CategoryTheory Limits
open TauCeti TauCeti.AlgebraicGeometry
open NajmanSupersingular.YOneModel
open SectionFive.GoodPrime TheoremTwelve.ArithmeticFull IgusaAuxiliaryModuli
open scoped MatrixGroups

namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

theorem specMap_closedFibre_iso {R A : Type} [CommRing R] [CommRing A]
    (a : R →+* A) (r : R) (I : Ideal R) (hr : I = Ideal.span {r}) :
    Nonempty (pullback (Spec.map (CommRingCat.ofHom a))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≅
      Spec (.of (A ⧸ Ideal.span {a r}))) := by
  let f := Spec.map (CommRingCat.ofHom a)
  let q := Ideal.Quotient.mk I
  let b := Spec.map (CommRingCat.ofHom q)
  let Y := pullback f b
  have : IsAffine Y := isAffine_of_isAffineHom (pullback.snd f b)
  let e := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have he : e.toRingHom.comp (chartCoefficients f ⊤) = a := by
    ext x
    change (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) ≫
      (Scheme.ΓSpecIso (.of A)).hom) x = a x
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rfl
  have hI : ((RingHom.ker q).map (chartCoefficients f ⊤)).map e.toRingHom =
      Ideal.span {a r} := by
    rw [Ideal.map_map, he, show RingHom.ker q = I from Ideal.mk_ker, hr, Ideal.map_span, Set.image_singleton]
  obtain ⟨v, _⟩ := exists_chartReductionRingEquiv (q := q)
    (IsPullback.of_hasPullback f b) Ideal.Quotient.mk_surjective (isAffineOpen_top (Spec (.of A)))
  have ht : (pullback.fst f b) ⁻¹ᵁ (⊤ : (Spec (.of A)).Opens) = ⊤ :=
    Scheme.Hom.preimage_top _
  rw [ht] at v
  let w := (Ideal.quotientEquiv _ _ e hI.symm).symm.trans v
  exact ⟨Y.isoSpec.trans (Scheme.Spec.mapIso w.toCommRingCatIso.op)⟩


variable (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
  (hg : ¬ p ∣ N) (hl : 4 ≤ N)

local notation "R" => DVR p
local notation "V" => goodPrimeFamily N p hg hl

/-- The arithmetic noncuspidal coarse quotient has reduced special fibre. -/
theorem arithmeticOpen_closed_isReduced :
    AlgebraicGeometry.IsReduced (pullback (arithmeticOpenStructure N p G hg hl)
      (Spec.algebraMap R (IsLocalRing.ResidueField R))) := by
  let σ := arithmeticAction N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl) G
  let _ := Scheme.globalSectionsMulSemiringAction σ
  let A := Γ((V).base, ⊤)
  let C := FixedPoints.subring A Gᵐᵒᵖ
  let f := (V).structureMap
  let u := arithmeticOpenStructure N p G hg hl
  have : IsAffine (V).base := goodPrimeFamily_affine N p hg hl
  let a : R →+* A := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  let c : R →+* C := a.codRestrict C (by
    intro x h
    have e := congrArg Scheme.Hom.appTop (arithmeticAction_over N (goodPrimeLevel N p hg) ((by decide : 3 ≤ 4).trans hl) G h⁻¹)
    rw [Scheme.Hom.comp_appTop] at e
    exact congrArg (fun t : Γ(Spec (.of R),⊤) ⟶ A ↦ t ((Scheme.ΓSpecIso (.of R)).inv x)) e)
  have hf : (V).base.toSpecΓ ≫ Spec.map (CommRingCat.ofHom a) = f := by
    change (V).base.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hu : u = Spec.map (CommRingCat.ofHom c) := by
    let q := arithmeticCoarseProjection N G p hg hl
    have hq : q ≫ u = f := by
      change q ≫ coarseAffineJ N p G hg hl ≫ _ = f
      rw [← Category.assoc, coarseAffineJ_comp, goodPrimeAffineJ_over]
    let _ : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
    have : Epi q := inferInstanceAs (Epi (affineSchemeQuotientπ σ))
    apply (cancel_epi q).mp
    rw [hq]
    change f = ((V).base.toSpecΓ ≫ Spec.map (CommRingCat.ofHom C.subtype)) ≫
      Spec.map (CommRingCat.ofHom c)
    rw [Category.assoc, ← Spec.map_comp]
    exact hf.symm
  have hs : Smooth f := (goodPrimeFamily_smooth N p hg hl).smooth
  have ha : Smooth (Spec.map (CommRingCat.ofHom a)) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @Smooth (V).base.toSpecΓ, hf]
    exact hs
  have hflat : a.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)).mp
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom a)))
  let := a.toAlgebra
  have : Module.Flat R A := hflat
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let b := Spec.algebraMap R (IsLocalRing.ResidueField R)
  have hA : IsReduced (A ⧸ Ideal.span {a r}) := by
    obtain ⟨i⟩ := specMap_closedFibre_iso a r (IsLocalRing.maximalIdeal R) hr.maximalIdeal_eq
    have := (pullback.snd (Spec.map (CommRingCat.ofHom a)) b).isReduced_of_smooth
    exact (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion i.inv)
  have hx : IsSMulRegular A r := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr.ne_zero)
  have hC : IsReduced (C ⧸ Ideal.span {c r}) := by
    refine @invariant_reduction_isReduced A Gᵐᵒᵖ _ _ _ (c r) ?_ hA
    intro z hz
    change a r * z = 0 at hz
    apply hx
    change a r * z = a r * 0
    rw [hz, mul_zero]
  change AlgebraicGeometry.IsReduced (pullback u b)
  rw [hu]
  obtain ⟨i⟩ := specMap_closedFibre_iso c r (IsLocalRing.maximalIdeal R) hr.maximalIdeal_eq
  exact isReduced_of_isOpenImmersion i.hom


/-- The noncuspidal special fibre is geometrically integral when the
determinant of the level subgroup is surjective. -/
theorem arithmeticOpen_closed_geometricallyIntegral
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤) :
    GeometricallyIntegral (pullback.snd (arithmeticOpenStructure N p G hg hl)
      (Spec.algebraMap R (IsLocalRing.ResidueField R))) := by
  let k := IsLocalRing.ResidueField R
  let u := arithmeticOpenStructure N p G hg hl
  let b := Spec.algebraMap R k
  let s := pullback.snd u b
  have : Finite k := Finite.of_equiv (ZMod p) (residueFieldIso p).symm.toEquiv
  have : AlgebraicGeometry.IsReduced (pullback u b) := arithmeticOpen_closed_isReduced N p G hg hl
  have : GeometricallyReduced s := geometricallyReduced_of_perfectField s
  suffices GeometricallyIrreducible s from
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ _
  let c := Spec.algebraMap k K
  let L := AlgebraicClosure K
  let v := Spec.algebraMap K L
  let _ : CharP k p := charP_of_injective_ringHom
    («f» := (residueFieldIso p).symm.toRingHom) (residueFieldIso p).symm.injective p
  let _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have H := arithmeticOpenSpecial_irreducible N p G hg hl ((v ≫ c) ≫ b) hd
  let e := pullbackLeftPullbackSndIso u b (v ≫ c)
  let e' := pullbackLeftPullbackSndIso s c v
  have : IrreducibleSpace (pullback s (v ≫ c) : Scheme) :=
    e.hom.homeomorph.irreducibleSpace_iff.mpr H
  have : IrreducibleSpace (pullback (pullback.snd s c) v : Scheme) :=
    e'.hom.homeomorph.irreducibleSpace_iff.mpr ‹_›
  have : Surjective v := inferInstanceAs (Surjective (Spec.algebraMap K L))
  let j := pullback.fst (pullback.snd s c) v
  exact j.surjective.irreducibleSpace j.continuous

#print axioms arithmeticOpen_closed_isReduced
#print axioms arithmeticOpen_closed_geometricallyIntegral

end
end Theorem13
