import IgusaOrdinaryScheme
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Supersingular
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! # The supersingular fibre of the iterated Verschiebung kernel

At a supersingular elliptic curve over an algebraically closed field the finite
flat level kernel has rank `p ^ e` and is supported at its identity point.
The kernel is the ambient group scheme for the Igusa generator condition.
-/

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry MonoidalCategory MonObj
open IgusaOrdinaryScheme

universe u
namespace IgusaSupersingularKernel
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (E : EllipticCurveGeom (Spec (CommRingCat.of K))) (p : ℕ) [Fact p.Prime] (hS : (p : Γ((Spec (CommRingCat.of K)), ⊤)) = 0)

/-- Relative Frobenius induces a group isomorphism on geometric points. -/
private noncomputable def frobeniusOnPoints :
    (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) ≃* (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (E.baseChange ((Spec (.of K)).frobenius p hS)).structureMap) := by
  let F := (E.relativeFrobenius p hS).hom.hom.hom
  have h := (E.isIsogeny_relativeFrobenius p hS).isIsogeny
  have : IsFinite F.left := h.isFinite
  have : Surjective F.left := h.surjective
  have : UniversallyInjective F.left := by
    change UniversallyInjective (E.relativeFrobenius p hS).hom.hom.hom.left
    rw [E.relativeFrobenius_left]; infer_instance
  apply MulEquiv.ofBijective (IsMonHom.monoidHom F (𝟙_ (Over (Spec (.of K)))))
  constructor
  · intro x y heq
    apply Over.OverMorphism.ext
    have inj : ∀ (L : Type u) [Field L], Function.Injective (fun g : Spec (.of L) ⟶ E.carrier ↦ g ≫ F.left) :=
      ((tfae_universallyInjective F.left).out 1 2).mp ‹UniversallyInjective F.left›
    exact inj K (congrArg (fun t ↦ t.left) heq)
  · intro y
    obtain ⟨x, hx⟩ := (F.left.exists_comp_eq_iff_mem_range y.left).mpr (F.left.surjective _)
    refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
    rw [← Over.w F, ← Category.assoc, hx]; exact Over.w y

private theorem pow_eq_one_implies_one (hs : E.IsSupersingular p) :
    ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap, x ^ p = 1 → x = 1 := by
  intro x hx
  let z := E.torsionPointsEquiv p (𝟙_ (Over (Spec (.of K)))) ⟨x, (zpow_natCast x p).trans hx⟩
  have hz := (EllipticCurveGeom.isSupersingular_iff_of_isAlgClosed (Fact.out : p.Prime).ne_zero).mp hs z
  simpa [z] using congrArg (fun y ↦ y ≫ E.torsionι p) hz

private theorem pow_eq_one_on_twist (hs : E.IsSupersingular p) (e : ℕ) :
    ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (twist E p hS e).structureMap, x ^ p = 1 → x = 1 := by
  induction e with
  | zero => exact pow_eq_one_implies_one E p hs
  | succ e ih =>
    let F := frobeniusOnPoints (twist E p hS e) p hS
    change ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk ((twist E p hS e).baseChange ((Spec (CommRingCat.of K)).frobenius p hS)).structureMap, x ^ p = 1 → x = 1
    intro x hx
    obtain ⟨y, rfl⟩ := F.surjective x
    rw [← map_pow, ← map_one F] at hx
    rw [ih y (F.injective hx), map_one]

private theorem comp_step_eq_one (hs : E.IsSupersingular p) (e : ℕ)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (twist E p hS (e+1)).structureMap)
    (hx : x ≫ (step E p hS e).hom.hom.hom = 1) : x = 1 := by
  let C := twist E p hS e
  let F := frobeniusOnPoints C p hS
  obtain ⟨y, rfl⟩ := F.surjective x
  change (y ≫ (C.relativeFrobenius p hS).hom.hom.hom) ≫ (C.verschiebung p hS).hom.hom.hom = 1 at hx
  have hFV := congrArg (fun t : C.toCommGrp ⟶ C.toCommGrp ↦ t.hom.hom.hom) (C.relativeFrobenius_verschiebung p hS)
  change (C.relativeFrobenius p hS).hom.hom.hom ≫ (C.verschiebung p hS).hom.hom.hom = _ at hFV
  have hcomp : (C.relativeFrobenius p hS).hom.hom.hom ≫ (C.verschiebung p hS).hom.hom.hom = C.mulBy p := by simpa using hFV
  rw [Category.assoc, hcomp] at hx
  change y ≫ C.mulBy p = 1 at hx
  rw [C.comp_mulBy, zpow_natCast] at hx
  exact (congrArg F (pow_eq_one_on_twist E p hS hs e y hx)).trans F.map_one

private theorem comp_iterate_eq_one (hs : E.IsSupersingular p) (e : ℕ)
    (x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (twist E p hS e).structureMap)
    (hx : x ≫ (iterate E p hS e).hom.hom.hom = 1) : x = 1 := by
  induction e with
  | zero =>
    change x ≫ 𝟙 _ = 1 at hx
    exact (Category.comp_id x).symm.trans hx
  | succ e ih =>
    apply comp_step_eq_one E p hS hs e x
    apply ih
    simpa [iterate, Category.assoc] using hx

/-- Over a supersingular elliptic curve, every geometric point of the `e`-fold
Verschiebung kernel is its identity. -/
theorem point_eq_one (hs : E.IsSupersingular p) (e : ℕ) (g : 𝟙_ (Over (Spec (.of K))) ⟶ (levelKernel E p hS e).X) : g = 1 := by
  let iso := GroupScheme.kernelPointsMulEquiv (iterate E p hS e).hom (𝟙_ (Over (Spec (.of K))))
  apply iso.injective
  apply Subtype.ext
  change (iso g).val = (iso 1).val
  rw [map_one]; apply comp_iterate_eq_one E p hS hs e
  exact (iso g).property

/-- The finite flat kernel has rank `p ^ e`, concentrated at a single scheme point. -/
theorem singleton_support_and_rank (hs : E.IsSupersingular p) (e : ℕ) :
    Subsingleton (levelKernel E p hS e).X.left ∧
      ∀ s, (levelKernel E p hS e).X.hom.finrank s = p ^ e := by
  refine ⟨?_, levelKernel_finrank E p hS e⟩
  let X := (levelKernel E p hS e).X
  let zeroPoint : 𝟙_ (Over (Spec (.of K))) ⟶ X := 1
  have atZero (x : X.left) : x = zeroPoint.left (IsLocalRing.closedPoint K) := by
    obtain ⟨g, hg, hx⟩ := X.hom.exists_comp_eq_and_apply_eq_of_isAlgClosed (Ω := K) x
    have hg' : g ≫ X.hom = 𝟙 _ := by
      simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using hg
    let z : 𝟙_ (Over (Spec (.of K))) ⟶ X := Over.homMk g hg'
    have heq : z = zeroPoint := point_eq_one E p hS hs e z
    exact (hx (IsLocalRing.closedPoint K)).symm.trans
      (congrArg (fun t ↦ t.left (IsLocalRing.closedPoint K)) heq)
  exact ⟨fun x y ↦ (atZero x).trans (atZero y).symm⟩

/-- Any nonempty closed subscheme of the supersingular kernel has exactly one
underlying point. This applies to a primitive generator model once its closed
immersion in the kernel and nonemptiness of its special fibre are established. -/
theorem existsUnique_point_of_closedSubscheme (hs : E.IsSupersingular p) (e : ℕ)
    {Z : Scheme.{u}} (i : Z ⟶ (levelKernel E p hS e).X.left) [IsClosedImmersion i]
    [Nonempty Z] : ∃! _ : Z, True := by
  have := (singleton_support_and_rank E p hS hs e).1
  obtain ⟨z⟩ := ‹Nonempty Z›
  exact ⟨z, trivial, fun w _ ↦ i.injective (Subsingleton.elim _ _)⟩

end IgusaSupersingularKernel
