import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.RestrictionEulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Topology.Sober
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.Frobenius.FiniteField
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Comma.Over

/-!
# The finite-flat projection formula for the Chow surface intersection pairing

This is a geometric input to the Frobenius estimate in Lemma 4.3 of
[Lower bounds for the gonality and the minimum density degree of modular curves]
(https://hexagonmath.org/2611.01082v1). A projective scheme of dimension at most one has a
two-affine cover, even for a nonreduced divisor obtained by finite flat pullback.

The resulting projection formula applies to all Picard classes. The final theorem
specializes it to the product of a curve automorphism and base-changed finite-field
Frobenius on a smooth integral projective surface.

Checked with Lean 4.37.0-rc1 against Tau Ceti commit
`0f7badd622bda95ada899548faae284fd15f0cde`. From that checkout run
`lake env lean /absolute/path/to/SurfaceFrobeniusProjection.lean`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k]

/-- Every projective scheme of dimension at most one is covered by two affine opens. The
first contains all component-generic points and the second contains its finite complement. -/
theorem exists_two_affine_opens_of_isProjectiveOver {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] (hX : topologicalKrullDim X ≤ 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hfin : (genericPoints X).Finite :=
    genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  obtain ⟨U, hU, hη, _⟩ := X.exists_isAffineOpen_superset_of_isProjectiveOver k
    (W := ⊤) hfin (by simp)
  let := specializationOrder (X := X)
  have hdim (x : X) : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans hX
  have hclosed (x : X) (hx : x ∉ U) : IsClosed ({x} : Set X) := by
    refine isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim ?_
    refine le_antisymm (hdim x) (Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr ?_))
    intro hmax
    apply hx
    apply hη
    refine TauCeti.mem_genericPoints_iff.mpr fun y hy ↦ ?_
    change x ≤ y at hy
    exact le_antisymm (hmax hy) hy
  let Z : Set X := (U : Set X)ᶜ
  have : T1Space Z := t1Space_iff_specializes_imp_eq.mpr fun x y hxy ↦ by
    apply Subtype.ext
    have h := Topology.IsInducing.subtypeVal.specializes_iff.mpr hxy
    exact (Set.mem_singleton_iff.mp (h.mem_closed (hclosed x x.property) rfl)).symm
  have hZclosed : IsClosed Z := U.isOpen.isClosed_compl
  have : QuasiSober Z := hZclosed.isClosedEmbedding_subtypeVal.quasiSober
  have : Finite Z := TopologicalSpace.NoetherianSpace.finite_of_t1Space
  obtain ⟨V, hV, hZ, _⟩ := X.exists_isAffineOpen_superset_of_isProjectiveOver k
    (W := ⊤) (Set.toFinite Z) (by simp)
  refine ⟨U, V, hU, hV, eq_top_iff.mpr ?_⟩
  intro x _
  exact TopologicalSpace.Opens.mem_sup.mpr (or_iff_not_imp_left.mpr fun hx ↦ hZ hx)

/-- Grothendieck vanishing in dimension one for a projective scheme, with no reducedness
hypothesis. -/
theorem subsingleton_cohomology_two_of_projective_dim_le_one {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] (hdim : topologicalKrullDim X ≤ 1)
    (F : X.Modules) [F.IsQuasicoherent] : Subsingleton (Cohomology F 2) :=
  subsingleton_cohomology_of_two_le_of_isSeparated (R := k)
    (exists_two_affine_opens_of_isProjectiveOver (k := k) hdim) F 2 le_rfl

section Restriction

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hdim : topologicalKrullDim I.subscheme ≤ 1)

include hdim in
private theorem classEulerCharBelow_sub_mul_of_projective_dim_le_one (a : LineBundleClass X) :
    LineBundleClass.eulerCharBelow k a 3 -
        LineBundleClass.eulerCharBelow k (a * LineBundleClass.mk hI.toInvertibleSheaf) 3 =
      LineBundleClass.eulerCharBelow k (LineBundleClass.pullback I.subschemeι a) 2 := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let e := InvertibleSheaf.tensorProductObjIso L hI.toInvertibleSheaf ≪≫
    whiskerLeftIso L.obj (eqToIso hI.toInvertibleSheaf_obj)
  have h := I.eulerCharBelow_sub_tensor_sheaf k E 2
    (fun i _ _ ↦ (finiteDimensional_cohomology_congr k e i).mp inferInstance)
    (fun _ _ ↦ inferInstance)
    (subsingleton_cohomology_two_of_projective_dim_le_one (k := k) hdim _)
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mk,
    LineBundleClass.eulerCharBelow_mk, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk, eulerCharBelow_congr k e 3]
  rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at h
  exact h

include hdim in
/-- The surface pairing with an effective Cartier divisor of dimension at most one can be read
as the negative degree of the inverse line bundle on the divisor. This signed form works also
on nonreduced divisors, where degree additivity was not required in the proof. -/
theorem classIntersectionNumber_eq_neg_eulerDegree_pullback_inv (a : LineBundleClass X) :
    Chow.classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      - LineBundleClass.eulerDegree k (LineBundleClass.pullback I.subschemeι a⁻¹) := by
  have hO := classEulerCharBelow_sub_mul_of_projective_dim_le_one (k := k) hI hdim 1
  have hL := classEulerCharBelow_sub_mul_of_projective_dim_le_one (k := k) hI hdim a⁻¹
  simp only [one_mul, LineBundleClass.pullback_one] at hO
  rw [Chow.classIntersectionNumber_eq, inv_inv, mul_comm (LineBundleClass.mk hI.toInvertibleSheaf),
    LineBundleClass.eulerDegree_eq_eulerCharBelow_sub]
  linarith

end Restriction

section Projection

variable {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [Y.IsProjectiveOver k] (f : X ⟶ Y) [f.IsOver (Spec (.of k))]
  [IsFinite f] [Flat f] {n : ℕ} (hf : ∀ x, f.finrank x = n)

include hf in
/-- Surface intersection scales by the finite flat degree when one factor is the class of an
integral Cartier divisor. The pullback of that divisor may be reducible or nonreduced. -/
theorem classIntersectionNumber_pullback_cartier_prime
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (a : LineBundleClass Y) :
    Chow.classIntersectionNumber k X
      (LineBundleClass.pullback f (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹)
      (LineBundleClass.pullback f a) =
      (n : ℤ) * Chow.classIntersectionNumber k Y (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a := by
  let J := I.comap f
  let g := subschemeMap J I f (I.le_map_comap f)
  have hpb : IsPullback J.subschemeι g f I.subschemeι := I.isPullback_comap_subschemeι f
  have : IsFinite g := MorphismProperty.of_isPullback (P := @IsFinite) hpb inferInstance
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) hpb inferInstance
  have : g.IsOver (Spec (.of k)) := ⟨by
    change g ≫ I.subschemeι ≫ Y ↘ Spec (.of k) = J.subschemeι ≫ X ↘ Spec (.of k)
    rw [← Category.assoc, hpb.w.symm, Category.assoc, comp_over]⟩
  have hgn (x : I.subscheme) : g.finrank x = n :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb x).trans (hf _)
  have hJ : J.IsEffectiveCartier := hI.comap f
  have hdimJ : topologicalKrullDim J.subscheme ≤ 1 := g.topologicalKrullDim_le.trans hdim
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have hpull (L : LineBundleClass Y) :
      LineBundleClass.pullback J.subschemeι (LineBundleClass.pullback f L) =
        LineBundleClass.pullback g (LineBundleClass.pullback I.subschemeι L) := by
    rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hpb.w]
  rw [LineBundleClass.pullback_inv, hI.pullback_mk_toInvertibleSheaf hJ,
    classIntersectionNumber_eq_neg_eulerDegree_pullback_inv (k := k) hJ hdimJ,
    classIntersectionNumber_eq_neg_eulerDegree_pullback_inv (k := k) hI hdim,
    ← LineBundleClass.pullback_inv, hpull,
    LineBundleClass.eulerDegree_pullback_of_finrank_eq k g hgn]
  ring

section AllClasses

variable [IsIntegral X] [IsIntegral Y]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]

include hf in
/-- The surface intersection pairing on integral locally factorial projective schemes of
dimension at most two scales by the degree of a finite flat map of constant rank. -/
theorem classIntersectionNumber_pullback_of_finrank_eq
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (a b : LineBundleClass Y) :
    Chow.classIntersectionNumber k X (LineBundleClass.pullback f a) (LineBundleClass.pullback f b) =
      (n : ℤ) * Chow.classIntersectionNumber k Y a b := by
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  let B (c : LineBundleClass Y) :=
    Chow.classIntersectionNumber k X (LineBundleClass.pullback f c) (LineBundleClass.pullback f b)
  let A (c : LineBundleClass Y) := Chow.classIntersectionNumber k Y c b
  have hB (c d : LineBundleClass Y) : B (c * d) = B c + B d := by
    simp only [B, LineBundleClass.pullback_mul, Chow.classIntersectionNumber_mul_left k hX]
  have hA (c d : LineBundleClass Y) : A (c * d) = A c + A d :=
    Chow.classIntersectionNumber_mul_left k hY c d b
  have hB1 : B 1 = 0 := by simp [B]
  have hA1 : A 1 = 0 := by simp [A]
  let G : Subgroup (LineBundleClass Y) := by
    refine { carrier := {c | B c = (n : ℤ) * A c}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }
    · intro c d hc hd
      change B c = (n : ℤ) * A c at hc
      change B d = (n : ℤ) * A d at hd
      change B (c * d) = (n : ℤ) * A (c * d)
      rw [hB, hA, hc, hd, mul_add]
    · change B 1 = (n : ℤ) * A 1
      simp [hB1, hA1]
    · intro c hc
      change B c = (n : ℤ) * A c at hc
      change B c⁻¹ = (n : ℤ) * A c⁻¹
      have hBinv := hB c c⁻¹
      have hAinv := hA c c⁻¹
      rw [mul_inv_cancel, hB1] at hBinv
      rw [mul_inv_cancel, hA1] at hAinv
      nlinarith only [hc, hBinv, congrArg ((n : ℤ) * ·) hAinv]
  have hprime (η : CodimensionOnePoint Y) :
      (LineBundleClass.mk
        (isEffectiveCartier_vanishingIdeal_closure_singleton η.property).toInvertibleSheaf)⁻¹ ∈ G := by
    let I := vanishingIdeal (⟨closure {(η : Y)}, isClosed_closure⟩ : TopologicalSpace.Closeds Y)
    let hI : I.IsEffectiveCartier :=
      isEffectiveCartier_vanishingIdeal_closure_singleton η.property
    have hdimI : topologicalKrullDim I.subscheme ≤ 1 := by
      rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι,
        range_subschemeι, coe_support_vanishingIdeal]
      refine topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
      · intro x
        exact WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hY)
      · exact Order.coheight_ne_zero.mp (by simp [η.property])
    exact classIntersectionNumber_pullback_cartier_prime (k := k) f hf hI hdimI b
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.weilToLineBundleClassHom_surjective
    (X := Y) (Additive.ofMul a)
  have hmem : (Scheme.CartierDivisor.weilToLineBundleClassHom Y D).toMul ∈ G := by
    clear hD
    induction D using Finsupp.induction_linear with
    | zero => simpa only [map_zero, toMul_zero] using G.one_mem
    | add D E hD hE => simpa only [map_add, toMul_add] using G.mul_mem hD hE
    | single η z =>
      rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, toMul_zsmul]
      exact G.zpow_mem (hprime η) z
  change a ∈ G
  simpa only [hD, toMul_ofMul] using hmem

end AllClasses

include hf in
/-- The finite-flat projection formula for smooth integral projective surfaces, whose local
factoriality follows from regularity and the dimension bound. -/
theorem classIntersectionNumber_pullback_of_smooth
    [IsIntegral X] [IsIntegral Y] [Smooth (X ↘ Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (a b : LineBundleClass Y) :
    Chow.classIntersectionNumber k X (LineBundleClass.pullback f a) (LineBundleClass.pullback f b) =
      (n : ℤ) * Chow.classIntersectionNumber k Y a b := by
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  have : IsRegular Y := IsRegular.of_smooth (Y ↘ Spec (.of k))
  have (x : X) : UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    IsRegular.uniqueFactorizationMonoid_stalk x
      (WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hX))
  have (y : Y) : UniqueFactorizationMonoid (Y.presheaf.stalk y) :=
    IsRegular.uniqueFactorizationMonoid_stalk y
      (WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim y).trans hY))
  exact classIntersectionNumber_pullback_of_finrank_eq (k := k) f hf hX hY a b

end Projection

section FrobeniusRank

open Scheme

/-- The iterated relative Frobenius of a smooth morphism of fixed relative dimension (d)
is finite flat of constant rank (p^{e d}). -/
theorem iterateRelativeFrobenius_finite_flat_rank {X S : Scheme.{u}} (f : X ⟶ S)
    (p d : ℕ) [Fact p.Prime] [SmoothOfRelativeDimension d f]
    (hp : (p : Γ(S, ⊤)) = 0) (e : ℕ) :
    IsFinite (f.iterateRelativeFrobenius p hp e) ∧
      Flat (f.iterateRelativeFrobenius p hp e) ∧
      ∀ y, (f.iterateRelativeFrobenius p hp e).finrank y = p ^ (e * d) := by
  induction e with
  | zero =>
    let i := f.iterateFrobeniusTwistZeroIso p hp
    have hi : f.iterateRelativeFrobenius p hp 0 = i.inv := by
      rw [← cancel_mono i.hom, Iso.inv_hom_id]
      exact f.iterateRelativeFrobenius_zero p hp
    rw [hi]
    refine ⟨inferInstance, inferInstance, fun y ↦ ?_⟩
    rw [Scheme.Hom.finrank_eq_one_of_isIso, zero_mul, pow_zero]
    rfl
  | succ e he =>
    let f' := pullback.snd f (S.iterateFrobenius p hp e)
    let i := f.iterateFrobeniusTwistSuccIso p hp e
    have : SmoothOfRelativeDimension d f' :=
      inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd f _))
    have : Smooth f' := SmoothOfRelativeDimension.smooth d f'
    have : IsFinite (f.iterateRelativeFrobenius p hp e) := he.1
    have : Flat (f.iterateRelativeFrobenius p hp e) := he.2.1
    have hfin : IsFinite (f.iterateRelativeFrobenius p hp e ≫ f'.relativeFrobenius p hp) :=
      inferInstance
    have hflat : Flat (f.iterateRelativeFrobenius p hp e ≫ f'.relativeFrobenius p hp) :=
      inferInstance
    rw [Scheme.Hom.iterateRelativeFrobenius_succ, ← Category.assoc]
    change IsFinite ((f.iterateRelativeFrobenius p hp e ≫ f'.relativeFrobenius p hp) ≫ i.hom) ∧
      Flat ((f.iterateRelativeFrobenius p hp e ≫ f'.relativeFrobenius p hp) ≫ i.hom) ∧
      ∀ y, (((f.iterateRelativeFrobenius p hp e ≫ f'.relativeFrobenius p hp) ≫ i.hom).finrank y) =
        p ^ ((e + 1) * d)
    refine ⟨inferInstance, inferInstance, fun y ↦ ?_⟩
    obtain ⟨z, rfl⟩ := i.hom.surjective y
    rw [Scheme.Hom.finrank_comp_right_of_isIso, Scheme.Hom.finrank_comp _ _ he.2.2,
      Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension f' hp d,
      Nat.add_mul, one_mul, pow_add]

end FrobeniusRank

section FrobeniusApplication

open Scheme

/-- The q-power Frobenius of a smooth scheme over a field with q elements has rank q^d,
where d is the relative dimension of the scheme. -/
theorem qPowerFrobenius_finite_flat_rank {A : Scheme.{u}} (a : A ⟶ Spec (.of k))
    (p d : ℕ) [Fact p.Prime] [CharP k p] [SmoothOfRelativeDimension d a]
    (e : ℕ) (he : Nat.card k = p ^ e) :
    IsFinite (qPowerFrobenius k a e he) ∧ Flat (qPowerFrobenius k a e he) ∧
      ∀ y, (qPowerFrobenius k a e he).finrank y = (Nat.card k) ^ d := by
  let hp := Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of k)
  let i := a.qPowerFrobeniusTwistIso p e he
  have h := iterateRelativeFrobenius_finite_flat_rank a p d hp e
  have : IsFinite (a.iterateRelativeFrobenius p hp e) := h.1
  have : Flat (a.iterateRelativeFrobenius p hp e) := h.2.1
  have hi : a.iterateRelativeFrobenius p hp e ≫ i.hom = qPowerFrobenius k a e he :=
    a.iterateRelativeFrobenius_qPowerFrobeniusTwistIso_hom p e he
  rw [← hi]
  refine ⟨inferInstance, inferInstance, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := i.hom.surjective y
  rw [Scheme.Hom.finrank_comp_right_of_isIso, h.2.2 z, he, pow_mul]

/-- Base change of the finite-field q-power Frobenius over an arbitrary extension of the base. -/
def geometricQPowerFrobenius {A S : Scheme.{u}} (a : A ⟶ Spec (.of k))
    (g : S ⟶ Spec (.of k)) {p : ℕ} [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) : pullback a g ⟶ pullback a g :=
  ((Over.pullback g).map (Over.homMk (U := Over.mk a) (V := Over.mk a)
    (qPowerFrobenius k a e he) (qPowerFrobenius_over k a e he))).left

@[reassoc (attr := simp)]
theorem geometricQPowerFrobenius_snd {A S : Scheme.{u}} (a : A ⟶ Spec (.of k))
    (g : S ⟶ Spec (.of k)) {p : ℕ} [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) :
    geometricQPowerFrobenius a g e he ≫ pullback.snd a g = pullback.snd a g := by
  simp [geometricQPowerFrobenius]

/-- The geometric Frobenius morphism is a base change of the original endomorphism. -/
theorem isPullback_geometricQPowerFrobenius {A S : Scheme.{u}} (a : A ⟶ Spec (.of k))
    (g : S ⟶ Spec (.of k)) {p : ℕ} [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) :
    IsPullback (geometricQPowerFrobenius a g e he)
      (pullback.fst a g) (pullback.fst a g) (qPowerFrobenius k a e he) :=
  Over.isPullback_pullback_map_left g _

/-- Base change preserves the rank q^d. -/
theorem geometricQPowerFrobenius_finite_flat_rank {A S : Scheme.{u}} (a : A ⟶ Spec (.of k))
    (g : S ⟶ Spec (.of k)) (p d : ℕ) [Fact p.Prime] [CharP k p]
    [SmoothOfRelativeDimension d a] (e : ℕ) (he : Nat.card k = p ^ e) :
    IsFinite (geometricQPowerFrobenius a g e he) ∧ Flat (geometricQPowerFrobenius a g e he) ∧
      ∀ y, (geometricQPowerFrobenius a g e he).finrank y = (Nat.card k) ^ d := by
  have hF := qPowerFrobenius_finite_flat_rank a p d e he
  have : IsFinite (qPowerFrobenius k a e he) := hF.1
  have : Flat (qPowerFrobenius k a e he) := hF.2.1
  have hs := isPullback_geometricQPowerFrobenius a g e he
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) hs.flip ‹_›,
    MorphismProperty.of_isPullback (P := @Flat) hs.flip ‹_›, fun y ↦ ?_⟩
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hs.flip y).trans (hF.2.2 _)

variable {C A S : Scheme.{u}} (c : C ⟶ S) (a : A ⟶ S)
  (τ : C ⟶ C) (F : A ⟶ A) (hτ : τ ≫ c = c) (hF : F ≫ a = a)

/-- The product endomorphism whose factors are τ and F. -/
def twistedProductEndomorphism : pullback c a ⟶ pullback c a :=
  pullback.map c a c a τ F (𝟙 S) (by simp [hτ]) (by simp [hF])

/-- When τ is an automorphism, τ × F is a base change of F. -/
theorem isPullback_twistedProductEndomorphism [IsIso τ] :
    IsPullback (twistedProductEndomorphism c a τ F hτ hF)
      (pullback.snd c a) (pullback.snd c a) F := by
  have hC : IsPullback c τ (𝟙 S) c := IsPullback.of_vert_isIso ⟨by simp [hτ]⟩
  have hswapped : IsPullback (twistedProductEndomorphism a c F τ hF hτ)
      (pullback.fst a c) (pullback.fst a c) F :=
    IsPullback.pullback_map_fst (by simp [hF]) hC
  refine hswapped.of_iso (pullbackSymmetry a c) (pullbackSymmetry a c) (.refl _) (.refl _)
    ?_ (by simp) (by simp) (by simp)
  apply pullback.hom_ext <;> simp [twistedProductEndomorphism]

/-- The product with an automorphism preserves the constant finite flat rank of F. -/
theorem twistedProductEndomorphism_finite_flat_rank [IsIso τ] [IsFinite F] [Flat F]
    {n : ℕ} (hrank : ∀ y, F.finrank y = n) :
    IsFinite (twistedProductEndomorphism c a τ F hτ hF) ∧
      Flat (twistedProductEndomorphism c a τ F hτ hF) ∧
      ∀ y, (twistedProductEndomorphism c a τ F hτ hF).finrank y = n := by
  have hs := isPullback_twistedProductEndomorphism c a τ F hτ hF
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) hs.flip ‹_›,
    MorphismProperty.of_isPullback (P := @Flat) hs.flip ‹_›, fun y ↦ ?_⟩
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hs.flip y).trans (hrank _)

end FrobeniusApplication

section SurfaceFrobenius

open Scheme

variable {K : Type u} [Field K] {C A : Scheme.{u}} (c : C ⟶ Spec (.of K))
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))

local notation "Xₛ" => (pullback c (pullback.snd a g) : Scheme)

/-- The intersection form on a smooth integral projective surface C × A_K is multiplied by q
under τ × F_q, where τ is an automorphism over K and A is a smooth curve over the field
of cardinality q. -/
theorem classIntersectionNumber_twisted_qPowerFrobenius
    (p : ℕ) [Fact p.Prime] [CharP k p] [SmoothOfRelativeDimension 1 a]
    (e : ℕ) (he : Nat.card k = p ^ e) (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    [IsIntegral Xₛ] [Smooth (pullback.fst c (pullback.snd a g) ≫ c)]
    (hproj : letI : Scheme.Over Xₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd a g) ≫ c⟩
             Scheme.IsProjectiveOver K (X := Xₛ))
    (hdim : topologicalKrullDim Xₛ ≤ 2) (L M : LineBundleClass Xₛ) :
    letI : Scheme.Over Xₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd a g) ≫ c⟩
    let f := twistedProductEndomorphism c (pullback.snd a g) τ
      (geometricQPowerFrobenius a g e he) hτ (geometricQPowerFrobenius_snd a g e he)
    Chow.classIntersectionNumber K Xₛ (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f M) =
      (Nat.card k : ℤ) * Chow.classIntersectionNumber K Xₛ L M := by
  let : Scheme.Over Xₛ (Spec (.of K)) := ⟨pullback.fst c (pullback.snd a g) ≫ c⟩
  let F := geometricQPowerFrobenius a g e he
  let f := twistedProductEndomorphism c (pullback.snd a g) τ F hτ
    (geometricQPowerFrobenius_snd a g e he)
  change Chow.classIntersectionNumber K Xₛ (LineBundleClass.pullback f L)
    (LineBundleClass.pullback f M) = (Nat.card k : ℤ) * Chow.classIntersectionNumber K Xₛ L M
  have : Scheme.IsProjectiveOver K (X := Xₛ) := hproj
  have : Smooth (Xₛ ↘ Spec (.of K)) :=
    inferInstanceAs (Smooth (pullback.fst c (pullback.snd a g) ≫ c))
  have : f.IsOver (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff]
    change f ≫ (pullback.fst c (pullback.snd a g) ≫ c) =
      pullback.fst c (pullback.snd a g) ≫ c
    simp [f, twistedProductEndomorphism, hτ]
  have hgeom := geometricQPowerFrobenius_finite_flat_rank a g p 1 e he
  have : IsFinite F := hgeom.1
  have : Flat F := hgeom.2.1
  have hprod : IsFinite f ∧ Flat f ∧ ∀ y, f.finrank y = Nat.card k := by
    simpa only [pow_one] using twistedProductEndomorphism_finite_flat_rank c (pullback.snd a g)
      τ F hτ (geometricQPowerFrobenius_snd a g e he) hgeom.2.2
  have : IsFinite f := hprod.1
  have : Flat f := hprod.2.1
  exact classIntersectionNumber_pullback_of_smooth f hprod.2.2 hdim hdim L M

end SurfaceFrobenius

section ComponentSupport

open Scheme

/-- The base change of a finite-field Frobenius remains a universal homeomorphism. -/
theorem geometricQPowerFrobenius_isUniversalHomeomorphism {A S : Scheme.{u}}
    (a : A ⟶ Spec (.of k)) (g : S ⟶ Spec (.of k)) {p : ℕ} [Fact p.Prime] [CharP k p]
    (e : ℕ) (he : Nat.card k = p ^ e) :
    IsUniversalHomeomorphism (geometricQPowerFrobenius a g e he) := by
  have hF : IsUniversalHomeomorphism (qPowerFrobenius k a e he) := by
    rw [qPowerFrobenius_eq_iterated]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
    (isPullback_geometricQPowerFrobenius a g e he).flip hF

/-- Twisting a finite-field Frobenius on the second factor by an automorphism on the first
factor still gives a universal homeomorphism, in every relative dimension. -/
theorem twistedProduct_qPowerFrobenius_isUniversalHomeomorphism {C A S : Scheme.{u}}
    (c : C ⟶ S) (a : A ⟶ Spec (.of k)) (g : S ⟶ Spec (.of k)) {p : ℕ}
    [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c) :
    IsUniversalHomeomorphism (twistedProductEndomorphism c (pullback.snd a g) τ
      (geometricQPowerFrobenius a g e he) hτ (geometricQPowerFrobenius_snd a g e he)) :=
  MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism)
    (isPullback_twistedProductEndomorphism c (pullback.snd a g) τ
      (geometricQPowerFrobenius a g e he) hτ (geometricQPowerFrobenius_snd a g e he)).flip
    (geometricQPowerFrobenius_isUniversalHomeomorphism a g e he)

/-- An irreducible divisor has irreducible support after pullback along a universal
homeomorphism. The pullback can have multiplicity. -/
theorem isIrreducible_support_comap_of_isUniversalHomeomorphism {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] (I : Y.IdealSheafData)
    (hI : IsIrreducible (I.support : Set Y)) :
    IsIrreducible ((I.comap f).support : Set X) := by
  let e := IsUniversalHomeomorphism.homeomorph f
  rw [support_comap]
  change IsIrreducible (e.toEquiv ⁻¹' (I.support : Set Y))
  rw [← e.toEquiv.image_symm_eq_preimage]
  exact hI.image e.symm e.symm.continuous.continuousOn

end ComponentSupport

#print axioms exists_two_affine_opens_of_isProjectiveOver
#print axioms subsingleton_cohomology_two_of_projective_dim_le_one
#print axioms classIntersectionNumber_eq_neg_eulerDegree_pullback_inv
#print axioms classIntersectionNumber_pullback_cartier_prime
#print axioms classIntersectionNumber_pullback_of_finrank_eq
#print axioms classIntersectionNumber_pullback_of_smooth
#print axioms iterateRelativeFrobenius_finite_flat_rank
#print axioms qPowerFrobenius_finite_flat_rank
#print axioms geometricQPowerFrobenius_snd
#print axioms geometricQPowerFrobenius_finite_flat_rank
#print axioms isPullback_twistedProductEndomorphism
#print axioms twistedProductEndomorphism_finite_flat_rank
#print axioms classIntersectionNumber_twisted_qPowerFrobenius
#print axioms geometricQPowerFrobenius_isUniversalHomeomorphism
#print axioms twistedProduct_qPowerFrobenius_isUniversalHomeomorphism
#print axioms isIrreducible_support_comap_of_isUniversalHomeomorphism

end
end GonalityDensity
