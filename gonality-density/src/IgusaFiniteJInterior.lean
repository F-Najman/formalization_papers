import IgusaFourJSeed
import IgusaAuxiliaryCommonMark
import ModularAffineJFinite

/-! # The finite affine j-map on the marked modular interior -/

open AlgebraicGeometry CategoryTheory IsLocalRing TauCeti TauCeti.AlgebraicGeometry Polynomial
open IgusaGonality IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaAuxiliaryOrdinary IgusaAuxiliaryModuli IgusaTameAction

namespace IgusaFiniteJInterior
noncomputable section

variable {K : Type} [Field K]

private def sectionRingHom (X : Scheme) [X.Over (Spec (.of K))] (s : Γ(X, ⊤)) :
    K[X] →+* Γ(X, ⊤) :=
  Polynomial.eval₂RingHom (Scheme.Modules.baseRingToGlobalSections K X) s

/-- The map to the affine line given by a global section. -/
def sectionMap (X : Scheme) [X.Over (Spec (.of K))] (s : Γ(X, ⊤)) :
    X ⟶ Spec (.of K[X]) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (sectionRingHom (K := K) X s))

@[reassoc] theorem sectionMap_comp (X Y : Scheme) [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (s : Γ(Y, ⊤)) :
    f ≫ sectionMap (K := K) Y s = sectionMap (K := K) X (f.appTop s) := by
  unfold sectionMap
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  apply congrArg (fun q => X.toSpecΓ ≫ Spec.map q)
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, sectionRingHom, CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
  · simp [sectionRingHom]

theorem sectionMap_over (X : Scheme) [X.Over (Spec (.of K))] (s : Γ(X, ⊤)) :
    sectionMap X s ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) =
      (X ↘ Spec (.of K)) := by
  rw [sectionMap, Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (Polynomial.C : K →+* K[X]) ≫
      CommRingCat.ofHom (sectionRingHom (K := K) X s) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop := by
    ext r
    simp [sectionRingHom]
  rw [h, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- On an affine scheme over the field, the section map is the map on spectra
defined by polynomial evaluation at the section. -/
theorem sectionMap_spec {A : Type} [CommRing A] [Algebra K A]
    (s : Γ(Spec (.of A), ⊤)) :
    let : (Spec (.of A)).Over (Spec (.of K)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K A))⟩
    sectionMap (K := K) (Spec (.of A)) s =
      Spec.map (CommRingCat.ofHom ((Polynomial.aeval (R := K) ((Scheme.ΓSpecIso (.of A)).hom s)).toRingHom)) := by
  let : (Spec (.of A)).Over (Spec (.of K)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap K A))⟩
  dsimp only
  rw [sectionMap, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, sectionRingHom, CommRingCat.hom_ofHom,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Scheme.Modules.baseRingToGlobalSections_apply]
    change (Scheme.ΓSpecIso (.of A)).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop ((Scheme.ΓSpecIso (.of K)).inv r)) =
      Polynomial.aeval ((Scheme.ΓSpecIso (.of A)).hom s) (Polynomial.C r)
    rw [Polynomial.aeval_C, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality,
      CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    rfl
  · simp [sectionRingHom]

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {M N : ℕ} [NeZero M] [NeZero N] (T : Mark K p M)

/-- The affine j-map of the actual elliptic family on a marked component. -/
def affineJ : T.base ⟶ Spec (.of K[X]) :=
  sectionMap (K := K) T.base (markedFamily T).curve.j

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- Forgetting part of a tame marking commutes with the affine j-map. -/
@[reassoc] theorem forgetMarkedBase_affineJ (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N) :
    forgetMarkedBase T hNM hN h3N ≫ affineJ (reduceMark T hNM hN h3N) = affineJ T := by
  let U := reduceMark T hNM hN h3N
  let f : T.base ⟶ U.base := forgetMarkedBase T hNM hN h3N
  let : f.IsOver (Spec (.of K)) := ⟨forgetMarkedBase_baseMap T hNM hN h3N⟩
  let F := forgetMarkedFamily T hNM hN h3N
  let jT : Γ(T.base, ⊤) := (markedFamily T).curve.j
  let jU : Γ(U.base, ⊤) := (markedFamily U).curve.j
  have hj : f.appTop jU = jT :=
    EllipticCurveGeom.appTop_j_of_isPullback F.isPullback F.zero_total
  change f ≫ sectionMap (K := K) U.base jU = sectionMap (K := K) T.base jT
  rw [sectionMap_comp, hj]

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
/-- Finiteness of the affine j-map is equivalent across a fine tame refinement. -/
theorem isFinite_affineJ_iff_refinement (hNM : N ∣ M) (hN : (N : K) ≠ 0) (h3N : 3 ≤ N) :
    IsFinite (affineJ T) ↔ IsFinite (affineJ (reduceMark T hNM hN h3N)) := by
  let U := reduceMark T hNM hN h3N
  let f := forgetMarkedBase T hNM hN h3N
  let : IsFinite f := (finiteEtale_forgetMarkedBase T hNM hN h3N).1
  let : Surjective f := surjective_forgetMarkedBase T hNM hN h3N
  have h : f ≫ affineJ U = affineJ T := forgetMarkedBase_affineJ T hNM hN h3N
  constructor
  · intro hfin
    have : IsFinite (f ≫ affineJ U) := h.symm ▸ hfin
    have : UniversallyClosed (affineJ U) := UniversallyClosed.of_comp_surjective f (affineJ U)
    have : IsAffine U.base := component_affine K N U.tame U.fine U.point
    let q := Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))
    have : LocallyOfFiniteType (affineJ U ≫ q) := by
      let j : Γ(U.base, ⊤) := (markedFamily U).curve.j
      have hw : affineJ U ≫ q = (U.base ↘ Spec (.of K)) := sectionMap_over U.base j
      rw [hw]
      exact (component_finiteType_quasiSeparated K N U.tame U.fine U.point).1
    have : LocallyOfFiniteType (affineJ U) := locallyOfFiniteType_of_comp (affineJ U) q
    exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨{ toUniversallyClosed := inferInstance }, inferInstance⟩
  · intro hfin
    have : IsFinite (affineJ U) := hfin
    rw [← h]
    infer_instance

#print axioms forgetMarkedBase_affineJ
#print axioms isFinite_affineJ_iff_refinement

end
end IgusaFiniteJInterior
