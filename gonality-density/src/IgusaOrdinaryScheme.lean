import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Frobenius.Isogeny
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.RationalPoint.Geometric
import Mathlib.Data.Nat.Totient

/-!
# The Igusa generator cover of an elliptic scheme

The kernel of the iterated Verschiebung and the forgetful map between such kernels
are constructed using Tau Ceti's scheme-level isogenies.

The usual geometric p-rank-one condition implies that the successive
Verschiebungs are étale. On that ordinary base, the complement of the smaller
kernel is finite étale of degree `φ(p ^ e)` and forgetting one level is finite
étale of degree `p`. Supersingular ramification and compactification of the
covers lie outside this construction.

This file accompanies §7 of Filip Najman's paper
<https://hexagonmath.org/2611.01082v1>. Check with `lake env lean` from a
Tau Ceti checkout at `0f7badd622bda95ada899548faae284fd15f0cde`.
-/

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry MonoidalCategory MonObj

universe u

namespace IgusaOrdinaryScheme

noncomputable section

section GeometricPoints

variable {S X U : Scheme.{u}} {K : Type u} [Field K]

private abbrev GeometricPoints (f : X ⟶ S) (a : Spec (.of K) ⟶ S) :=
  {g : Spec (.of K) ⟶ X // g ≫ f = a}

private def overPointsEquiv (f : X ⟶ S) (a : Spec (.of K) ⟶ S) :
    (Over.mk a ⟶ Over.mk f) ≃ GeometricPoints f a where
  toFun g := ⟨g.left, Over.w g⟩
  invFun g := Over.homMk g.val g.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem bijective_comp_of_universallyInjective {X Y : Over S} [IsAlgClosed K]
    (a : Spec (.of K) ⟶ S) (f : X ⟶ Y)
    [IsFinite f.left] [UniversallyInjective f.left] [Surjective f.left] :
    Function.Bijective (fun g : Over.mk a ⟶ X ↦ g ≫ f) := by
  classical
  have lift_exists (y : Over.mk a ⟶ Y) : ∃ x : Spec (.of K) ⟶ X.left, x ≫ f.left = y.left := by
    let q := pullback.snd f.left y.left
    have : IsFinite q := inferInstanceAs (IsFinite (pullback.snd f.left y.left))
    have : Surjective q := inferInstanceAs (Surjective (pullback.snd f.left y.left))
    obtain ⟨z, _⟩ := q.surjective (IsLocalRing.closedPoint K)
    obtain ⟨g, hg, _⟩ := q.exists_comp_eq_and_apply_eq_of_isAlgClosed (Ω := K) z
    have hgid : g ≫ q = 𝟙 _ := by
      simpa only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using hg
    refine ⟨g ≫ pullback.fst f.left y.left, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hgid, Category.id_comp]
  constructor
  · intro g h hgh
    have heq : g.left ≫ f.left = h.left ≫ f.left := congrArg (fun x ↦ x.left) hgh
    let q := pullback.snd f.left (h.left ≫ f.left)
    let g' := pullback.lift g.left (𝟙 _) (by simpa using heq)
    let h' := pullback.lift (f := f.left) (g := h.left ≫ f.left) h.left (𝟙 _) (by simp)
    have : UniversallyInjective q := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback f.left (h.left ≫ f.left)) ‹UniversallyInjective f.left›
    have hg' : g' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
    have hh' : h' ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
    have hpt : g' (IsLocalRing.closedPoint K) = h' (q (g' (IsLocalRing.closedPoint K))) := by
      apply q.injective
      exact (congrArg (fun F : Spec (.of K) ⟶ Spec (.of K) ↦
        F (q (g' (IsLocalRing.closedPoint K)))) hh').symm
    have hsec : g' = h' :=
      ((eq_comp_comp_iff_of_section hh' g' (IsLocalRing.closedPoint K)).mpr hpt).trans
        (by rw [hg']; exact Category.id_comp h')
    apply Over.OverMorphism.ext
    simpa [g', h'] using congrArg (fun t ↦ t ≫ pullback.fst f.left (h.left ≫ f.left)) hsec
  · intro y
    obtain ⟨x, hx⟩ := lift_exists y
    have hw : x ≫ X.hom = a := (Over.w f).symm ▸
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) hx).trans (Over.w y)))
    exact ⟨Over.homMk x hw, Over.OverMorphism.ext hx⟩

private def geometricPointsPullbackEquiv (f : X ⟶ S) (a : Spec (.of K) ⟶ S) :
    (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (pullback.snd f a)) ≃ GeometricPoints f a where
  toFun g := ⟨g.left ≫ pullback.fst f a, by
    have hg : g.left ≫ pullback.snd f a = 𝟙 _ := Over.w g
    rw [Category.assoc, pullback.condition, ← Category.assoc, hg]
    change (𝟙 (Spec (.of K))) ≫ a = a
    exact Category.id_comp _⟩
  invFun g := Over.homMk (pullback.lift g.val (𝟙 _) (by simpa using g.property)) (by simp)
  left_inv g := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp
    · simpa using (Over.w g).symm
  right_inv g := Subtype.ext (pullback.lift_fst _ _ _)

private theorem geometricPoints_finite (f : X ⟶ S) [IsFinite f] (a : Spec (.of K) ⟶ S) :
    Finite (GeometricPoints f a) := by
  let q := pullback.snd f a
  have : IsFinite q := inferInstanceAs (IsFinite (pullback.snd f a))
  have : IsAffine (pullback f a) := isAffine_of_isAffineHom q
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom.toAlgebra
  have hq : algebraMap K Γ(pullback f a, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom := rfl
  have : Module.Finite K Γ(pullback f a, ⊤) := q.moduleFinite_appTop hq
  have := Finite.algHom K Γ(pullback f a, ⊤) K
  exact Finite.of_equiv _ ((geometricPointsPullbackEquiv f a).symm.trans
    (q.pointsEquivAlgHom hq)).symm

private theorem geometricPoints_card_eq_rank [IsAlgClosed K]
    (f : X ⟶ S) [IsFinite f] [Etale f] (a : Spec (.of K) ⟶ S) (x : Spec (.of K)) :
    Nat.card (GeometricPoints f a) = f.finrank (a x) := by
  rw [Nat.card_congr (geometricPointsPullbackEquiv f a).symm]
  rw [Scheme.Hom.natCard_eq_finrank_of_etale _ x, Scheme.Hom.finrank_pullback_snd]

private theorem etale_of_geomRank_le_card {S X : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (h : ∀ s : S, f.finrank s ≤ Nat.card (GeometricPoints f (S.fromSpecAlgebraicClosure s))) :
    Etale f := by
  have : FormallyUnramified f := by
    apply FormallyUnramified.of_formallyUnramified_fiberToSpecResidueField f
    intro s
    let L := AlgebraicClosure (S.residueField s)
    let a := S.fromSpecAlgebraicClosure s
    let t : Spec (.of L) ⟶ Spec (.of (S.residueField s)) :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) L))
    let x : Spec (.of L) := IsLocalRing.closedPoint L
    have hn := h s
    change _ ≤ Nat.card (GeometricPoints f a) at hn
    rw [Nat.card_congr (geometricPointsPullbackEquiv f a).symm] at hn
    have heta : Etale (pullback.snd f a) :=
      (pullback.snd f a).etale_of_finrank_le_natCard x (by
        rw [Scheme.Hom.finrank_pullback_snd]
        simpa [a] using hn)
    have hpb := (IsPullback.of_hasPullback f (t ≫ S.fromSpecResidueField s)).of_right'
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s))
    have ht : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) t :=
      ⟨⟨⟨fun z ↦ ⟨x, Subsingleton.elim _ _⟩⟩,
        Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)⟩, inferInstance⟩
    have : Etale (f.fiberToSpecResidueField s) :=
      MorphismProperty.of_isPullback_of_descendsAlong hpb.flip ht heta
    infer_instance
  exact Etale.of_formallyUnramified_of_flat f

private def geometricPointsOpenEquiv (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ S)
    (a : Spec (.of K) ⟶ S) :
    GeometricPoints (j ≫ f) a ≃
      {g : GeometricPoints f a // g.val (IsLocalRing.closedPoint K) ∈ Set.range j} where
  toFun g := ⟨⟨g.val ≫ j, (Category.assoc _ _ _).trans g.property⟩,
    g.val (IsLocalRing.closedPoint K), rfl⟩
  invFun g :=
    let hr : Set.range g.val.val ⊆ Set.range j := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact g.property
    ⟨IsOpenImmersion.lift j g.val.val hr, by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, g.val.property]⟩
  left_inv g := by
    apply Subtype.ext
    apply (cancel_mono j).mp
    exact IsOpenImmersion.lift_fac _ _ _
  right_inv g := Subtype.ext (Subtype.ext (IsOpenImmersion.lift_fac _ _ _))

private theorem geomPoint_in_range_iff {X Y : Over S} (a : Spec (.of K) ⟶ S)
    (j : X ⟶ Y) [IsOpenImmersion j.left] (g : Over.mk a ⟶ Y) :
    g.left (IsLocalRing.closedPoint K) ∈ Set.range j.left ↔
      ∃ z : Over.mk a ⟶ X, z ≫ j = g := by
  constructor
  · intro h
    have hr : Set.range g.left ⊆ Set.range j.left := by
      rintro _ ⟨x, rfl⟩
      change (Spec (.of K) : Scheme) at x
      rw [Subsingleton.elim x (IsLocalRing.closedPoint K)]
      exact h
    let z := IsOpenImmersion.lift j.left g.left hr
    have hz : z ≫ j.left = g.left := IsOpenImmersion.lift_fac _ _ _
    have hw : z ≫ X.hom = a := (Over.w j).symm ▸
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) hz).trans (Over.w g)))
    exact ⟨Over.homMk z hw, Over.OverMorphism.ext hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.left (IsLocalRing.closedPoint K), rfl⟩

private theorem rank_add_complement (j : U ⟶ X) [IsOpenImmersion j] (f : X ⟶ S)
    [IsFinite f] [Etale f] [IsFinite (j ≫ f)] [Etale (j ≫ f)]
    (V : X.Opens) [IsFinite (V.ι ≫ f)] [Etale (V.ι ≫ f)]
    (hc : (V : Set X) = (Set.range j)ᶜ) (s : S) :
    f.finrank s = (j ≫ f).finrank s + (V.ι ≫ f).finrank s := by
  classical
  let A := AlgebraicClosure (S.residueField s)
  let a := S.fromSpecAlgebraicClosure s
  let Q : Set (GeometricPoints f a) :=
    {g | g.val (IsLocalRing.closedPoint A) ∈ Set.range j}
  let e₁ : GeometricPoints (j ≫ f) a ≃ Q := geometricPointsOpenEquiv j f a
  let e₂ : GeometricPoints (V.ι ≫ f) a ≃ (Qᶜ : Set (GeometricPoints f a)) :=
    (geometricPointsOpenEquiv V.ι f a).trans (Equiv.subtypeEquivRight (fun _ ↦ by
      rw [Scheme.Opens.range_ι, hc]
      rfl))
  have := geometricPoints_finite (j ≫ f) a
  have := geometricPoints_finite (V.ι ≫ f) a
  have hsum := Nat.card_congr ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl Q))
  let t : Spec (.of A) := IsLocalRing.closedPoint A
  rw [Nat.card_sum, geometricPoints_card_eq_rank (j ≫ f) a t,
    geometricPoints_card_eq_rank (V.ι ≫ f) a t, geometricPoints_card_eq_rank f a t] at hsum
  simpa [a] using hsum.symm

end GeometricPoints

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
variable (hS : (p : Γ(S, ⊤)) = 0)

section Ordinarity

variable {K : Type u} [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ S)

private def frobeniusPointsEquiv :
    (Over.mk a ⟶ Over.mk E.structureMap) ≃*
      (Over.mk a ⟶ Over.mk (E.baseChange (S.frobenius p hS)).structureMap) := by
  let F := (E.relativeFrobenius p hS).hom.hom.hom
  have hf := (E.isIsogeny_relativeFrobenius p hS).isIsogeny
  have : IsFinite F.left := hf.isFinite
  have : Surjective F.left := hf.surjective
  have : UniversallyInjective F.left := by
    change UniversallyInjective (E.relativeFrobenius p hS).hom.hom.hom.left
    rw [E.relativeFrobenius_left]
    infer_instance
  exact MulEquiv.ofBijective (IsMonHom.monoidHom F (Over.mk a))
    (bijective_comp_of_universallyInjective a F)

private def twistTorsionPointsEquiv :
    (Over.mk a ⟶ (E.torsion p).X) ≃
      (Over.mk a ⟶ ((E.baseChange (S.frobenius p hS)).torsion p).X) :=
  let e := frobeniusPointsEquiv E p hS a
  (E.torsionPointsEquiv p _).symm.trans <|
    (e.toEquiv.subtypeEquiv (fun x ↦ by
      change x ^ (p : ℤ) = 1 ↔ e x ^ (p : ℤ) = 1
      rw [← map_zpow, ← map_one e]
      exact e.injective.eq_iff.symm)).trans <|
    (E.baseChange (S.frobenius p hS)).torsionPointsEquiv p _

private def verschiebungKernelPointsEquiv :
    (Over.mk a ⟶ (E.torsion p).X) ≃
      (Over.mk a ⟶ (kernel (E.verschiebung p hS).hom).X) := by
  let V := (E.verschiebung p hS).hom
  let F := (E.relativeFrobenius p hS).hom.hom.hom
  let e := frobeniusPointsEquiv E p hS a
  have hFV : F ≫ V.hom.hom = E.mulBy p := by
    have h := congrArg (fun f : E.toCommGrp ⟶ E.toCommGrp ↦ f.hom.hom.hom)
      (E.relativeFrobenius_verschiebung p hS)
    change F ≫ V.hom.hom = _ at h
    simpa using h
  refine (E.torsionPointsEquiv p _).symm.trans <|
    (e.toEquiv.subtypeEquiv (fun x ↦ ?_)).trans (GroupScheme.kernelPointsMulEquiv V _).symm.toEquiv
  rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
  change x ^ (p : ℤ) = 1 ↔ (x ≫ F) ≫ V.hom.hom = 1
  rw [Category.assoc, hFV, E.comp_mulBy]

end Ordinarity

/-- The successive Frobenius twists of an elliptic scheme in characteristic `p`. -/
def twist : ℕ → EllipticCurveGeom S
  | 0 => E
  | n + 1 => (twist n).baseChange (S.frobenius p hS)

/-- The Verschiebung from twist `n + 1` to twist `n`. -/
abbrev step (n : ℕ) :
    (twist E p hS (n + 1)).toCommGrp ⟶ (twist E p hS n).toCommGrp :=
  (twist E p hS n).verschiebung p hS

/-- Geometric ordinarity requires `p` geometric points in the `p`-torsion of every fiber. -/
def IsGeometricallyOrdinary : Prop :=
  ∀ s : S, Nat.card (Over.mk (S.fromSpecAlgebraicClosure s) ⟶ (E.torsion p).X) = p

theorem IsGeometricallyOrdinary.twist (hOrd : IsGeometricallyOrdinary E p) (n : ℕ) :
    IsGeometricallyOrdinary (twist E p hS n) p := by
  induction n with
  | zero => exact hOrd
  | succ n ih =>
      intro s
      exact (Nat.card_congr (twistTorsionPointsEquiv (IgusaOrdinaryScheme.twist E p hS n) p hS
        (S.fromSpecAlgebraicClosure s))).symm.trans (ih s)

set_option maxHeartbeats 1000000 in
/-- Geometric ordinarity implies that every Verschiebung in the tower is étale. -/
theorem step_etale_of_isGeometricallyOrdinary (hOrd : IsGeometricallyOrdinary E p) (n : ℕ) :
    Etale (step E p hS n).hom.hom.hom.left := by
  let T := twist E p hS n
  let V := (step E p hS n).hom
  let f := (kernel V).X.hom
  have hV := T.isogenyOfDegree_verschiebung p hS
  have : IsFinite V.hom.hom.left := hV.isIsogeny.isFinite
  have : Flat V.hom.hom.left := hV.isIsogeny.flat
  have : Surjective V.hom.hom.left := hV.isIsogeny.surjective
  have : LocallyOfFinitePresentation V.hom.hom.left :=
    EllipticCurveGeom.locallyOfFinitePresentation_hom_hom_hom_left (step E p hS n)
  apply (Grp.etale_iff_etale_kernel V).mpr
  change Etale f
  have : IsFinite f := inferInstanceAs (IsFinite (kernel V).X.hom)
  have : Flat f := inferInstanceAs (Flat (kernel V).X.hom)
  have : LocallyOfFinitePresentation f := inferInstanceAs (LocallyOfFinitePresentation (kernel V).X.hom)
  apply etale_of_geomRank_le_card
  intro s
  let a := S.fromSpecAlgebraicClosure s
  change f.finrank s ≤ Nat.card (GeometricPoints f a)
  have hf : f.finrank s = p := hV.degree_eq s
  apply le_of_eq
  calc
    f.finrank s = p := hf
    _ = Nat.card (Over.mk a ⟶ (T.torsion p).X) :=
      ((IsGeometricallyOrdinary.twist E p hS hOrd n) s).symm
    _ = Nat.card (Over.mk a ⟶ (kernel V).X) :=
      Nat.card_congr (verschiebungKernelPointsEquiv T p hS a)
    _ = Nat.card (GeometricPoints f a) := Nat.card_congr (overPointsEquiv f a)

/-- The composite Verschiebung from the `n`th twist to the original curve. -/
def iterate : (n : ℕ) → (twist E p hS n).toCommGrp ⟶ E.toCommGrp
  | 0 => 𝟙 _
  | n + 1 => step E p hS n ≫ iterate n

/-- The composite from the `(n + 1)`st twist to the first twist. -/
def tail : (n : ℕ) → (twist E p hS (n + 1)).toCommGrp ⟶ (twist E p hS 1).toCommGrp
  | 0 => 𝟙 _
  | n + 1 => step E p hS (n + 1) ≫ tail n

set_option maxHeartbeats 1200000 in
private theorem comp_tail_eq_one_iff {K : Type u} [Field K] [IsAlgClosed K]
    (a : Spec (.of K) ⟶ S) (n : ℕ)
    (x : Over.mk a ⟶ Over.mk (twist E p hS (n + 1)).structureMap) :
    x ≫ (tail E p hS n).hom.hom.hom = 1 ↔ x ^ (p ^ n) = 1 := by
  induction n with
  | zero =>
      change x ≫ 𝟙 _ = 1 ↔ x ^ (p ^ 0 : ℕ) = 1
      rw [Category.comp_id, pow_zero, pow_one]
  | succ n ih =>
      let T := twist E p hS (n + 1)
      let T' := T.baseChange (S.frobenius p hS)
      change (Over.mk a ⟶ Over.mk T'.structureMap) at x
      let V := T.verschiebung p hS
      let F := T.relativeFrobenius p hS
      let y : Over.mk a ⟶ Over.mk T.structureMap := x ≫ V.hom.hom.hom
      let e := frobeniusPointsEquiv T p hS a
      have hVF : V.hom.hom.hom ≫ F.hom.hom.hom = T'.mulBy p := by
        have h := congrArg (fun q : T'.toCommGrp ⟶ T'.toCommGrp ↦ q.hom.hom.hom)
          (T.verschiebung_relativeFrobenius p hS)
        change V.hom.hom.hom ≫ F.hom.hom.hom = _ at h
        simpa using h
      have hp : e y = x ^ p := by
        change (x ≫ V.hom.hom.hom) ≫ F.hom.hom.hom = x ^ p
        exact (Category.assoc x V.hom.hom.hom F.hom.hom.hom).trans <|
          (congrArg (x ≫ ·) hVF).trans ((T'.comp_mulBy x p).trans (zpow_natCast x p))
      change x ≫ (V.hom.hom.hom ≫ (tail E p hS n).hom.hom.hom) = 1 ↔ _
      rw [← Category.assoc x V.hom.hom.hom (tail E p hS n).hom.hom.hom]
      change y ≫ (tail E p hS n).hom.hom.hom = 1 ↔ _
      rw [ih]
      change y ^ (p ^ n) = 1 ↔
        x ^ (p ^ (n + 1)) = (1 : Over.mk a ⟶ Over.mk T'.structureMap)
      rw [pow_succ', pow_mul, ← hp]
      change y ^ (p ^ n) = 1 ↔ (e y) ^ (p ^ n) = 1
      rw [← map_pow, ← map_one e]
      exact e.injective.eq_iff.symm

private theorem tail_comp_step (n : ℕ) :
    tail E p hS n ≫ step E p hS 0 = iterate E p hS (n + 1) := by
  induction n with
  | zero =>
      change 𝟙 _ ≫ step E p hS 0 = step E p hS 0 ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  | succ n ih =>
      change (step E p hS (n + 1) ≫ tail E p hS n) ≫ step E p hS 0 =
        step E p hS (n + 1) ≫ iterate E p hS (n + 1)
      rw [Category.assoc, ih]
      rfl

theorem iterate_isogenyOfDegree (n : ℕ) :
    GroupScheme.IsogenyOfDegree (iterate E p hS n).hom (p ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact GroupScheme.isogenyOfDegree_one_iff.mpr (by change IsIso (𝟙 _); infer_instance)
  | succ n ih =>
      exact pow_succ' p n ▸
        ((twist E p hS n).isogenyOfDegree_verschiebung p hS).comp ih

theorem tail_isogenyOfDegree (n : ℕ) :
    GroupScheme.IsogenyOfDegree (tail E p hS n).hom (p ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact GroupScheme.isogenyOfDegree_one_iff.mpr (by change IsIso (𝟙 _); infer_instance)
  | succ n ih =>
      exact pow_succ' p n ▸
        ((twist E p hS (n + 1)).isogenyOfDegree_verschiebung p hS).comp ih

/-- The `n`th Igusa kernel, including its group-scheme structure. -/
abbrev levelKernel (n : ℕ) := kernel (iterate E p hS n).hom

/-- The proper subgroup of the `(n + 1)`st kernel coming from the tail of the iteration. -/
abbrev smallerKernel (n : ℕ) := kernel (tail E p hS n).hom

/-- The forgetful homomorphism between consecutive Igusa kernels. -/
def forget (n : ℕ) : levelKernel E p hS (n + 1) ⟶ levelKernel E p hS n :=
  kernel.map _ _ (step E p hS n).hom (𝟙 _) (by simp [iterate])

/-- The inclusion of the smaller kernel into the full kernel. -/
def smallerInclusion (n : ℕ) :
    smallerKernel E p hS n ⟶ levelKernel E p hS (n + 1) :=
  kernel.map _ _ (𝟙 _) (step E p hS 0).hom
    (by
      rw [Category.id_comp]
      exact congrArg (fun f ↦ f.hom) (tail_comp_step E p hS n))

private theorem isPullback_forget (n : ℕ) :
    IsPullback (forget E p hS n) (kernel.ι (iterate E p hS (n + 1)).hom)
      (kernel.ι (iterate E p hS n).hom) (step E p hS n).hom := by
  have h := GroupScheme.isPullback_kernel (iterate E p hS (n + 1)).hom
  have h' := GroupScheme.isPullback_kernel (iterate E p hS n).hom
  have hw : forget E p hS n ≫ kernel.ι (iterate E p hS n).hom =
      kernel.ι (iterate E p hS (n + 1)).hom ≫ (step E p hS n).hom := by
    exact kernel.lift_ι _ _ _
  refine IsPullback.of_right ?_ hw h'.flip
  rw [Limits.comp_zero]
  change IsPullback (0 : levelKernel E p hS (n + 1) ⟶ Grp.trivial (Over S))
    (kernel.ι (iterate E p hS (n + 1)).hom) 0 (iterate E p hS (n + 1)).hom
  exact h.flip

private def forgetSmaller (n : ℕ) : smallerKernel E p hS (n + 1) ⟶ smallerKernel E p hS n :=
  kernel.map _ _ (step E p hS (n + 1)).hom (𝟙 _) (by simp [tail])

private theorem smallerInclusion_kernel_ι (n : ℕ) :
    smallerInclusion E p hS n ≫ kernel.ι (iterate E p hS (n + 1)).hom =
      kernel.ι (tail E p hS n).hom := by simp [smallerInclusion]

private theorem factors_smaller_iff {K : Type u} [Field K] [IsAlgClosed K]
    (a : Spec (.of K) ⟶ S) (n : ℕ) (g : Over.mk a ⟶ (levelKernel E p hS (n + 1)).X) :
    (∃ z : Over.mk a ⟶ (smallerKernel E p hS n).X,
      z ≫ (smallerInclusion E p hS n).hom.hom = g) ↔ g ^ (p ^ n) = 1 := by
  let j := (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom
  let i := (smallerInclusion E p hS n).hom.hom
  let k := (kernel.ι (tail E p hS n).hom).hom.hom
  have hik : i ≫ j = k := congrArg (fun f ↦ f.hom.hom) (smallerInclusion_kernel_ι E p hS n)
  have hfac : (∃ z, z ≫ i = g) ↔ (∃ z, z ≫ k = g ≫ j) := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [← hik, ← Category.assoc, hz]⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (cancel_mono j).mp (by rwa [Category.assoc, hik])⟩
  change (∃ z, z ≫ i = g) ↔ _
  rw [hfac]
  have hk := GroupScheme.exists_comp_kernel_ι_hom_iff (f := (tail E p hS n).hom) (g ≫ j)
  refine hk.trans ((comp_tail_eq_one_iff E p hS a n (g ≫ j)).trans ?_)
  let m := IsMonHom.monoidHom j (Over.mk a)
  change m g ^ (p ^ n) = 1 ↔ g ^ (p ^ n) = 1
  rw [← map_pow, ← map_one m]
  exact (show Function.Injective m from fun _ _ h ↦ (cancel_mono j).mp h).eq_iff

private theorem isPullback_smallerInclusions (n : ℕ) :
    IsPullback (smallerInclusion E p hS (n + 1)) (forgetSmaller E p hS n)
      (forget E p hS (n + 1)) (smallerInclusion E p hS n) := by
  have hbig := (isPullback_forget E p hS (n + 1)).flip
  have hsmall := GroupScheme.isPullback_kernel (tail E p hS (n + 1)).hom
  have hlower := GroupScheme.isPullback_kernel (tail E p hS n).hom
  have hsmallComm : forgetSmaller E p hS n ≫ kernel.ι (tail E p hS n).hom =
      kernel.ι (tail E p hS (n + 1)).hom ≫ (step E p hS (n + 1)).hom :=
    kernel.lift_ι _ _ _
  have hsmallPB : IsPullback (kernel.ι (tail E p hS (n + 1)).hom) (forgetSmaller E p hS n)
      (step E p hS (n + 1)).hom (kernel.ι (tail E p hS n).hom) := by
    apply (IsPullback.of_right ?_ hsmallComm hlower.flip).flip
    rw [Limits.comp_zero]
    change IsPullback (0 : smallerKernel E p hS (n + 1) ⟶ Grp.trivial (Over S))
      (kernel.ι (tail E p hS (n + 1)).hom) 0 (tail E p hS (n + 1)).hom
    exact hsmall.flip
  have hw : smallerInclusion E p hS (n + 1) ≫ forget E p hS (n + 1) =
      forgetSmaller E p hS n ≫ smallerInclusion E p hS n := by
    apply (cancel_mono (kernel.ι (iterate E p hS (n + 1)).hom)).mp
    have hforget : forget E p hS (n + 1) ≫ kernel.ι (iterate E p hS (n + 1)).hom =
        kernel.ι (iterate E p hS (n + 2)).hom ≫ (step E p hS (n + 1)).hom :=
      kernel.lift_ι _ _ _
    rw [Category.assoc, Category.assoc, hforget,
      ← Category.assoc, smallerInclusion_kernel_ι, smallerInclusion_kernel_ι, hsmallComm]
  apply IsPullback.of_right ?_ hw hbig
  rw [smallerInclusion_kernel_ι, smallerInclusion_kernel_ι]
  exact hsmallPB

/-- The forgetful map of underlying schemes is a pullback of the next Verschiebung. -/
theorem isPullback_forget_left (n : ℕ) :
    IsPullback (forget E p hS n).hom.hom.left (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom.left
      (kernel.ι (iterate E p hS n).hom).hom.hom.left (step E p hS n).hom.hom.hom.left :=
  (isPullback_forget E p hS n).map (Grp.forget (Over S) ⋙ Over.forget S)

instance levelKernel_isFinite (n : ℕ) : IsFinite (levelKernel E p hS n).X.hom := by
  have := (iterate_isogenyOfDegree E p hS n).isIsogeny.isFinite
  infer_instance

instance levelKernel_flat (n : ℕ) : Flat (levelKernel E p hS n).X.hom := by
  have := (iterate_isogenyOfDegree E p hS n).isIsogeny.flat
  infer_instance

instance smallerKernel_isFinite (n : ℕ) : IsFinite (smallerKernel E p hS n).X.hom := by
  have := (tail_isogenyOfDegree E p hS n).isIsogeny.isFinite
  infer_instance

instance smallerKernel_flat (n : ℕ) : Flat (smallerKernel E p hS n).X.hom := by
  have := (tail_isogenyOfDegree E p hS n).isIsogeny.flat
  infer_instance

theorem levelKernel_finrank (n : ℕ) (s : S) :
    (levelKernel E p hS n).X.hom.finrank s = p ^ n :=
  (iterate_isogenyOfDegree E p hS n).degree_eq s

theorem smallerKernel_finrank (n : ℕ) (s : S) :
    (smallerKernel E p hS n).X.hom.finrank s = p ^ n :=
  (tail_isogenyOfDegree E p hS n).degree_eq s

instance forget_isFinite (n : ℕ) : IsFinite (forget E p hS n).hom.hom.left :=
  MorphismProperty.of_isPullback (isPullback_forget_left E p hS n).flip
    ((twist E p hS n).isogenyOfDegree_verschiebung p hS).isIsogeny.isFinite

instance forget_flat (n : ℕ) : Flat (forget E p hS n).hom.hom.left :=
  MorphismProperty.of_isPullback (isPullback_forget_left E p hS n).flip
    ((twist E p hS n).isogenyOfDegree_verschiebung p hS).isIsogeny.flat

theorem forget_finrank (n : ℕ) (x : (levelKernel E p hS n).X.left) :
    (forget E p hS n).hom.hom.left.finrank x = p := by
  have h := ((twist E p hS n).isogenyOfDegree_verschiebung p hS).isIsogeny
  have : IsFinite (step E p hS n).hom.hom.hom.left := h.isFinite
  have : Flat (step E p hS n).hom.hom.hom.left := h.flat
  have : Surjective (step E p hS n).hom.hom.hom.left := h.surjective
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_forget_left E p hS n).flip,
    GroupScheme.finrank_hom_hom_left]
  exact ((twist E p hS n).isogenyOfDegree_verschiebung p hS).degree_eq _

section Etale

variable (hEtale : ∀ n, Etale (step E p hS n).hom.hom.hom.left)
include hEtale

theorem iterate_etale (n : ℕ) : Etale (iterate E p hS n).hom.hom.hom.left := by
  induction n with
  | zero =>
      change Etale (𝟙 E.carrier)
      infer_instance
  | succ n ih =>
      change Etale ((step E p hS n).hom.hom.hom.left ≫ (iterate E p hS n).hom.hom.hom.left)
      have := hEtale n
      infer_instance

theorem tail_etale (n : ℕ) : Etale (tail E p hS n).hom.hom.hom.left := by
  induction n with
  | zero =>
      change Etale (𝟙 (twist E p hS 1).carrier)
      infer_instance
  | succ n ih =>
      change Etale ((step E p hS (n + 1)).hom.hom.hom.left ≫ (tail E p hS n).hom.hom.hom.left)
      have := hEtale (n + 1)
      infer_instance

theorem levelKernel_etale (n : ℕ) : Etale (levelKernel E p hS n).X.hom :=
  Grp.etale_kernel_hom _ (iterate_etale E p hS hEtale n)

theorem smallerKernel_etale (n : ℕ) : Etale (smallerKernel E p hS n).X.hom :=
  Grp.etale_kernel_hom _ (tail_etale E p hS hEtale n)

theorem forget_etale (n : ℕ) : Etale (forget E p hS n).hom.hom.left :=
  MorphismProperty.of_isPullback (isPullback_forget_left E p hS n).flip (hEtale n)

omit hEtale in
private theorem smallerInclusion_ι (n : ℕ) :
    (smallerInclusion E p hS n).hom.hom.left ≫ (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom.left =
      (kernel.ι (tail E p hS n).hom).hom.hom.left := by
  exact congrArg (fun f ↦ f.hom.hom.left) (smallerInclusion_kernel_ι E p hS n)

omit hEtale in
private theorem mono_smallerInclusion (n : ℕ) :
    Mono (smallerInclusion E p hS n).hom.hom.left := by
  have h : Mono ((smallerInclusion E p hS n).hom.hom.left ≫
      (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom.left) := by
    rw [smallerInclusion_ι]
    infer_instance
  exact mono_of_mono (smallerInclusion E p hS n).hom.hom.left
    (kernel.ι (iterate E p hS (n + 1)).hom).hom.hom.left

omit hEtale in
private theorem smallerInclusion_finite (n : ℕ) :
    IsFinite (smallerInclusion E p hS n).hom.hom.left := by
  have : IsFinite ((smallerInclusion E p hS n).hom.hom.left ≫
      (levelKernel E p hS (n + 1)).X.hom) := by
    rw [Over.w]
    infer_instance
  exact IsFinite.of_comp (smallerInclusion E p hS n).hom.hom.left
    (levelKernel E p hS (n + 1)).X.hom

private theorem smallerInclusion_etale (n : ℕ) :
    Etale (smallerInclusion E p hS n).hom.hom.left := by
  have : Etale (levelKernel E p hS (n + 1)).X.hom := levelKernel_etale E p hS hEtale _
  have : Etale ((smallerInclusion E p hS n).hom.hom.left ≫
      (levelKernel E p hS (n + 1)).X.hom) := by
    rw [Over.w]
    exact smallerKernel_etale E p hS hEtale _
  exact Etale.of_comp (smallerInclusion E p hS n).hom.hom.left
    (levelKernel E p hS (n + 1)).X.hom

private theorem smallerInclusion_open (n : ℕ) :
    IsOpenImmersion (smallerInclusion E p hS n).hom.hom.left := by
  have := mono_smallerInclusion E p hS n
  have := smallerInclusion_etale E p hS hEtale n
  exact IsOpenImmersion.of_etale_of_universallyInjective (smallerInclusion E p hS n).hom.hom.left

/-- The generator locus is the clopen complement of the kernel of the shorter Verschiebung.
The index is one less than the exponent of the Igusa level. -/
def generatorOpen (n : ℕ) : (levelKernel E p hS (n + 1)).X.left.Opens :=
  ⟨(Set.range (smallerInclusion E p hS n).hom.hom.left)ᶜ, by
    have := smallerInclusion_finite E p hS n
    exact (smallerInclusion E p hS n).hom.hom.left.isClosedMap.isClosed_range.isOpen_compl⟩

/-- The scheme of generators of the Igusa kernel of level `p ^ (n + 1)`. -/
abbrev generators (n : ℕ) := (generatorOpen E p hS n : Scheme)

abbrev generatorStructureMap (n : ℕ) : generators E p hS n ⟶ S :=
  (generatorOpen E p hS n).ι ≫ (levelKernel E p hS (n + 1)).X.hom

theorem generatorStructureMap_finite (n : ℕ) :
    IsFinite (generatorStructureMap E p hS n) := by
  have ho := smallerInclusion_open E p hS hEtale n
  have hc : IsClosedImmersion (generatorOpen E p hS n).ι := by
    refine IsClosedImmersion.of_isPreimmersion _ ?_
    rw [Scheme.Opens.range_ι]
    exact (smallerInclusion E p hS n).hom.hom.left.isOpenEmbedding.isOpen_range.isClosed_compl
  infer_instance

theorem generatorStructureMap_etale (n : ℕ) :
    Etale (generatorStructureMap E p hS n) := by
  have := levelKernel_etale E p hS hEtale (n + 1)
  infer_instance

/-- The Igusa generator cover is finite étale of degree `φ(p ^ (n + 1))` on the étale base. -/
theorem generatorStructureMap_finrank (n : ℕ) (s : S) :
    (generatorStructureMap E p hS n).finrank s = (p ^ (n + 1)).totient := by
  have := smallerInclusion_open E p hS hEtale n
  have := levelKernel_etale E p hS hEtale (n + 1)
  have := generatorStructureMap_finite E p hS hEtale n
  have := generatorStructureMap_etale E p hS hEtale n
  have hcomp : (smallerInclusion E p hS n).hom.hom.left ≫
      (levelKernel E p hS (n + 1)).X.hom = (smallerKernel E p hS n).X.hom := Over.w _
  have : IsFinite ((smallerInclusion E p hS n).hom.hom.left ≫
      (levelKernel E p hS (n + 1)).X.hom) := by rw [hcomp]; infer_instance
  have : Etale ((smallerInclusion E p hS n).hom.hom.left ≫
      (levelKernel E p hS (n + 1)).X.hom) := by
    rw [hcomp]
    exact smallerKernel_etale E p hS hEtale n
  have heq := rank_add_complement (smallerInclusion E p hS n).hom.hom.left
    (levelKernel E p hS (n + 1)).X.hom (generatorOpen E p hS n) rfl s
  rw [levelKernel_finrank, hcomp, smallerKernel_finrank] at heq
  rw [Nat.totient_prime_pow_succ Fact.out, mul_tsub, Nat.mul_one]
  rw [pow_succ] at heq
  exact Nat.eq_sub_of_add_eq (by simpa only [add_comm] using heq.symm)

set_option maxHeartbeats 1000000 in
/-- A geometric point of the kernel is in the Igusa generator scheme exactly when it has full
order `p ^ (n + 1)` in its group of points. -/
theorem mem_generatorOpen_iff_orderOf {K : Type u} [Field K] [IsAlgClosed K]
    (a : Spec (.of K) ⟶ S) (n : ℕ) (g : Over.mk a ⟶ (levelKernel E p hS (n + 1)).X) :
    g.left (IsLocalRing.closedPoint K) ∈ generatorOpen E p hS n ↔ orderOf g = p ^ (n + 1) := by
  let f := (levelKernel E p hS (n + 1)).X.hom
  let x : Spec (.of K) := IsLocalRing.closedPoint K
  have : Etale f := levelKernel_etale E p hS hEtale (n + 1)
  have : IsFinite f := levelKernel_isFinite E p hS (n + 1)
  have hcard : Nat.card (Over.mk a ⟶ (levelKernel E p hS (n + 1)).X) = p ^ (n + 1) :=
    (Nat.card_congr (overPointsEquiv f a)).trans
      ((geometricPoints_card_eq_rank f a x).trans (levelKernel_finrank E p hS (n + 1) (a x)))
  have hdiv : orderOf g ∣ p ^ (n + 1) := hcard ▸ orderOf_dvd_natCard g
  have := smallerInclusion_open E p hS hEtale n
  change ¬(g.left x ∈ Set.range (smallerInclusion E p hS n).hom.hom.left) ↔ _
  rw [geomPoint_in_range_iff a (smallerInclusion E p hS n).hom.hom g,
    factors_smaller_iff E p hS a n]
  obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdiv
  constructor
  · intro hg
    have hi' : i = n + 1 := by
      by_contra hne
      have hib : i ≤ n := by omega
      exact hg (orderOf_dvd_iff_pow_eq_one.mp (heq ▸ pow_dvd_pow p hib))
    exact heq.trans (congrArg (p ^ ·) hi')
  · intro hg hpow
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hg] at hd
    exact (not_le_of_gt (pow_lt_pow_right₀ (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n)))
      (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hd)

/-- The generator locus upstairs is the inverse image of the generator locus downstairs. -/
theorem generatorOpen_preimage (n : ℕ) :
    (forget E p hS (n + 1)).hom.hom.left ⁻¹ᵁ generatorOpen E p hS n =
      generatorOpen E p hS (n + 1) := by
  have := smallerInclusion_open E p hS hEtale n
  have := smallerInclusion_open E p hS hEtale (n + 1)
  have hpb : IsPullback (smallerInclusion E p hS (n + 1)).hom.hom.left
      (forgetSmaller E p hS n).hom.hom.left (forget E p hS (n + 1)).hom.hom.left
      (smallerInclusion E p hS n).hom.hom.left :=
    (isPullback_smallerInclusions E p hS n).map (Grp.forget (Over S) ⋙ Over.forget S)
  have hs := Scheme.preimage_opensRange_of_isPullback hpb.flip
  ext x
  change ¬((forget E p hS (n + 1)).hom.hom.left x ∈
      Set.range (smallerInclusion E p hS n).hom.hom.left) ↔
    ¬(x ∈ Set.range (smallerInclusion E p hS (n + 1)).hom.hom.left)
  exact not_congr (SetLike.ext_iff.mp hs x)

/-- The forgetful map on the schemes of Igusa generators. -/
def generatorForget (n : ℕ) : generators E p hS (n + 1) ⟶ generators E p hS n :=
  (((levelKernel E p hS (n + 2)).X.left).isoOfEq
      (generatorOpen_preimage E p hS hEtale n).symm).hom ≫
    (forget E p hS (n + 1)).hom.hom.left ∣_ generatorOpen E p hS n

@[reassoc]
theorem generatorForget_ι (n : ℕ) :
    generatorForget E p hS hEtale n ≫ (generatorOpen E p hS n).ι =
      (generatorOpen E p hS (n + 1)).ι ≫ (forget E p hS (n + 1)).hom.hom.left := by
  simp [generatorForget]

@[reassoc]
theorem generatorForget_structureMap (n : ℕ) :
    generatorForget E p hS hEtale n ≫ generatorStructureMap E p hS n =
      generatorStructureMap E p hS (n + 1) := by
  rw [generatorStructureMap, generatorStructureMap, generatorForget_ι_assoc, Over.w]

theorem generatorForget_finite (n : ℕ) : IsFinite (generatorForget E p hS hEtale n) := by
  unfold generatorForget
  infer_instance

theorem generatorForget_etale (n : ℕ) : Etale (generatorForget E p hS hEtale n) := by
  have := forget_etale E p hS hEtale (n + 1)
  unfold generatorForget
  infer_instance

/-- Forgetting one level on the generator schemes is finite étale of degree `p`. -/
theorem generatorForget_finrank (n : ℕ) (x : generators E p hS n) :
    (generatorForget E p hS hEtale n).finrank x = p := by
  unfold generatorForget
  rw [Scheme.Hom.finrank_comp_left_of_isIso,
    Scheme.Hom.finrank_of_isPullback _ _ _ _
      (isPullback_morphismRestrict (forget E p hS (n + 1)).hom.hom.left
        (generatorOpen E p hS n)).flip]
  exact forget_finrank E p hS (n + 1) _

end Etale

/-- The ordinary Igusa generator cover is finite étale of degree `φ(p ^ (n + 1))`. -/
theorem generatorStructureMap_of_isGeometricallyOrdinary (hOrd : IsGeometricallyOrdinary E p)
    (n : ℕ) : IsFinite (generatorStructureMap E p hS n) ∧ Etale (generatorStructureMap E p hS n) ∧
      ∀ s : S, (generatorStructureMap E p hS n).finrank s = (p ^ (n + 1)).totient := by
  have h := step_etale_of_isGeometricallyOrdinary E p hS hOrd
  exact ⟨generatorStructureMap_finite E p hS h n, generatorStructureMap_etale E p hS h n,
    generatorStructureMap_finrank E p hS h n⟩

/-- On the ordinary base the transition map of the Igusa generator covers is finite étale of degree `p`. -/
theorem generatorForget_of_isGeometricallyOrdinary (hOrd : IsGeometricallyOrdinary E p) (n : ℕ) :
    let f := generatorForget E p hS (step_etale_of_isGeometricallyOrdinary E p hS hOrd) n
    IsFinite f ∧ Etale f ∧ ∀ x, f.finrank x = p := by
  have h := step_etale_of_isGeometricallyOrdinary E p hS hOrd
  exact ⟨generatorForget_finite E p hS h n, generatorForget_etale E p hS h n,
    generatorForget_finrank E p hS h n⟩

#print axioms step_etale_of_isGeometricallyOrdinary
#print axioms iterate_isogenyOfDegree
#print axioms tail_isogenyOfDegree
#print axioms forget_finrank
#print axioms forget_etale
#print axioms generatorStructureMap_finrank
#print axioms mem_generatorOpen_iff_orderOf
#print axioms generatorForget_finrank
#print axioms generatorForget_etale
#print axioms generatorStructureMap_of_isGeometricallyOrdinary
#print axioms generatorForget_of_isGeometricallyOrdinary

end
end IgusaOrdinaryScheme
