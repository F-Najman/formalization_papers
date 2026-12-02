import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Rank from a geometric fiber on the modular open

A geometric point over the generic point of the target identifies its fiber with the embeddings
of the source function field over the target function field. In characteristic zero their number
is the degree of the finite extension.
-/

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionFiveGenericDegree

noncomputable section

private def genericOpenLift {U X : Scheme} [IsIntegral U] [IsIntegral X]
    (i : U ⟶ X) [IsOpenImmersion i] : Spec X.functionField ⟶ U :=
  Spec.map (inv i.functionFieldMap) ≫ U.fromSpecStalk (genericPoint U)

@[reassoc]
private theorem genericOpenLift_comp {U X : Scheme} [IsIntegral U] [IsIntegral X]
    (i : U ⟶ X) [IsOpenImmersion i] :
    genericOpenLift i ≫ i = X.fromSpecStalk (genericPoint X) := by
  rw [genericOpenLift, Category.assoc, ← i.SpecMap_functionFieldMap_fromSpecStalk,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

private theorem eq_generic_of_map_eq_generic {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Nontrivial Y] (F : X ⟶ Y) [UniversallyClosed F] (hX : topologicalKrullDim X ≤ 1)
    {x : X} (hx : F x = genericPoint Y) : x = genericPoint X := by
  by_contra hn
  have hc := (Scheme.isClosed_singleton_of_ne_genericPoint hX hn)
  have hclosed : IsClosed ({genericPoint Y} : Set Y) := by
    simpa [hx] using F.isClosedMap _ hc
  exact not_subsingleton Y ⟨fun a b ↦
    (((genericPoint_specializes a).mem_closed hclosed rfl : a = genericPoint Y)).trans
      ((genericPoint_specializes b).mem_closed hclosed rfl : b = genericPoint Y).symm⟩

private theorem specMap_fromSpecStalk_closedPoint {X : Scheme} {x : X} {R : CommRingCat}
    [IsLocalRing R] (a : X.presheaf.stalk x ⟶ R) [IsLocalHom a.hom] :
    (Spec.map a ≫ X.fromSpecStalk x) (IsLocalRing.closedPoint R) = x :=
  (Scheme.Hom.comp_apply (Spec.map a) (X.fromSpecStalk x) (IsLocalRing.closedPoint R)).trans
    ((congrArg (fun p : Spec (X.presheaf.stalk x) ↦ X.fromSpecStalk x p)
      (Spec_closedPoint (f := a))).trans Scheme.fromSpecStalk_closedPoint)

private theorem exists_specMap_comp_of_generic {X : Scheme} [IsIntegral X]
    {K : Type} [Field K] (z : Spec (.of K) ⟶ X)
    (hz : z (IsLocalRing.closedPoint (CommRingCat.of K)) = genericPoint X) :
    ∃ a : X.functionField ⟶ CommRingCat.of K,
      Spec.map a ≫ X.fromSpecStalk (genericPoint X) = z := by
  obtain ⟨⟨x, ⟨a, ha⟩⟩, h⟩ :=
    (SpecToEquivOfLocalRing X (CommRingCat.of K)).symm.surjective z
  have : IsLocalHom a.hom := ha
  change Spec.map a ≫ X.fromSpecStalk x = z at h
  have hx : x = genericPoint X := by
    let p : Spec (.of K) := IsLocalRing.closedPoint (CommRingCat.of K)
    have he := congrArg (fun t : Spec (.of K) ⟶ X ↦ t p) h
    exact (specMap_fromSpecStalk_closedPoint a).symm.trans (he.trans hz)
  subst x
  exact ⟨a, h⟩

/-- A finite flat extension between rational curves has the rank of the geometric fibers on the
given pair of nonempty open subschemes. -/
theorem finrank_eq_of_geometricFiberCard {U V X Y : Scheme}
    [IsIntegral U] [IsIntegral V] [X.Over (Spec (.of ℚ))] [Y.Over (Spec (.of ℚ))]
    [X.IsCurveOver ℚ] [Y.IsCurveOver ℚ]
    (i : U ⟶ X) [IsOpenImmersion i] (j : V ⟶ Y) [IsOpenImmersion j]
    (F : X ⟶ Y) [IsDominant F] [IsFinite F] [Flat F] (f : U ⟶ V)
    (hsquare : i ≫ F = f ≫ j) (d : ℕ)
    (hcount : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (y : Spec (.of K) ⟶ V),
      Nat.card {x : Spec (.of K) ⟶ U // x ≫ f = y} = d) (y : Y) : F.finrank y = d := by
  let A := F.functionFieldMap.hom.fieldRange
  let K := AlgebraicClosure X.functionField
  have : CharZero X.functionField := algebraRat.charZero _
  let : Algebra A K := ((algebraMap X.functionField K).comp (algebraMap A X.functionField)).toAlgebra
  have : Module.Finite A X.functionField := Module.finite_of_finrank_pos (by
    rw [show Module.finrank A X.functionField = F.finrank (F (genericPoint X)) from
      (F.finrank_eq_finrank_fieldRange_functionFieldMap _).symm]
    exact F.one_le_finrank_map _)
  let ρ := F.functionFieldMap.hom.rangeRestrictField
  let η : Y.functionField ⟶ CommRingCat.of K :=
    CommRingCat.ofHom ((algebraMap A K).comp ρ)
  let v : Spec (.of K) ⟶ V := Spec.map η ≫ genericOpenLift j
  have hv : v ≫ j = Spec.map η ≫ Y.fromSpecStalk (genericPoint Y) := by
    simp only [v, Category.assoc, genericOpenLift_comp]
  have hφ (φ : X.functionField →ₐ[A] K) :
      F.functionFieldMap ≫ CommRingCat.ofHom φ.toRingHom = η := by
    ext t
    exact φ.commutes (ρ t)
  let point (φ : X.functionField →ₐ[A] K) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ genericOpenLift i
  have hp (φ : X.functionField →ₐ[A] K) :
      point φ ≫ i = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X) := by
    simp only [point, Category.assoc, genericOpenLift_comp]
  let toPoint (φ : X.functionField →ₐ[A] K) : {x : Spec (.of K) ⟶ U // x ≫ f = v} :=
    ⟨point φ, by
      apply (cancel_mono j).mp
      rw [Category.assoc, ← hsquare, ← Category.assoc, hp, Category.assoc,
        ← F.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc]
      exact (congrArg (fun a : Y.functionField ⟶ CommRingCat.of K ↦
        Spec.map a ≫ Y.fromSpecStalk (genericPoint Y)) (hφ φ)).trans hv.symm⟩
  have hinj : Function.Injective toPoint := by
    intro a b hab
    have h := congrArg (fun x : {x : Spec (.of K) ⟶ U // x ≫ f = v} ↦ x.val ≫ i) hab
    change point a ≫ i = point b ≫ i at h
    rw [hp, hp, cancel_mono, Spec.map_inj] at h
    exact AlgHom.ext fun t ↦ congrArg (fun g : X.functionField ⟶ CommRingCat.of K ↦ g t) h
  have hsurj : Function.Surjective toPoint := by
    intro z
    have hz : (z.val ≫ i) ≫ F = Spec.map η ≫ Y.fromSpecStalk (genericPoint Y) := by
      rw [Category.assoc, hsquare, ← Category.assoc, z.property, hv]
    have hzg : (z.val ≫ i) (IsLocalRing.closedPoint (CommRingCat.of K)) = genericPoint X := by
      have := Scheme.IsCurveOver.nontrivial ℚ Y
      apply eq_generic_of_map_eq_generic F (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℚ).le
      let p : Spec (.of K) := IsLocalRing.closedPoint (CommRingCat.of K)
      have he := congrArg (fun t : Spec (.of K) ⟶ Y ↦ t p) hz
      have : IsLocalHom η.hom := inferInstance
      exact he.trans (specMap_fromSpecStalk_closedPoint η)
    obtain ⟨a, ha⟩ := exists_specMap_comp_of_generic (z.val ≫ i) hzg
    have hcompat : F.functionFieldMap ≫ a = η := by
      apply Spec.map_injective
      apply (cancel_mono (Y.fromSpecStalk (genericPoint Y))).mp
      rw [Spec.map_comp, Category.assoc, F.SpecMap_functionFieldMap_fromSpecStalk,
        ← Category.assoc, ha, hz]
    let b : X.functionField →ₐ[A] K := ⟨a.hom, by
      intro t
      obtain ⟨s, rfl⟩ := F.functionFieldMap.hom.rangeRestrictField_bijective.surjective t
      exact congrArg (fun g : Y.functionField ⟶ CommRingCat.of K ↦ g s) hcompat⟩
    refine ⟨b, Subtype.ext ?_⟩
    apply (cancel_mono i).mp
    exact (hp b).trans ha
  rw [F.finrank_eq_finrank_fieldRange_functionFieldMap]
  exact (AlgHom.natCard_of_splits A X.functionField K (fun t ↦ IsAlgClosed.splits _)).symm.trans
    ((Nat.card_congr (Equiv.ofBijective toPoint ⟨hinj, hsurj⟩)).trans (hcount K v))

#print axioms finrank_eq_of_geometricFiberCard

end

end SectionFiveGenericDegree
