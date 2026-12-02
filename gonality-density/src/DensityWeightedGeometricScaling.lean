import DensityWeightedEuler

/-!
# Weighted Frobenius scaling for a geometric curve section

A complete-intersection curve may be chosen after extending the finite ground field.
Its conjugate section is a flat base change along scalar Frobenius and carries
the same polarization. The corresponding map of product sections is finite flat
of rank q. The ambient weighted intersection therefore scales by q.

This file uses DensityWeightedEuler and its dependencies from the same pinned
Tau Ceti build. The endpoint takes a smooth curve section, the required surface
properties of its products, and projectivity of the ambient product as inputs.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

/-- Flat pullback preserves a polarized Cartier flag. The terminal scheme is
exhibited with its Cartesian square, so it can be compared to any specified model
of the pulled-back intersection. -/
theorem PolarizedCartierFlag.exists_flat_baseChange {A A' B : Scheme.{u}}
    {H : LineBundleClass A} {i : B ⟶ A} {n : ℕ} (flag : PolarizedCartierFlag H B i n)
    (f : A' ⟶ A) [Flat f] :
    ∃ (B' : Scheme.{u}) (j : B' ⟶ A') (s : B' ⟶ B), IsPullback s j i f ∧
      Nonempty (PolarizedCartierFlag (LineBundleClass.pullback f H) B' j n) := by
  induction flag with
  | base =>
    exact ⟨A', 𝟙 _, f, IsPullback.of_vert_isIso ⟨by simp⟩, ⟨.base⟩⟩
  | @cut B i n previous I hI hclass ih =>
    obtain ⟨B', j, s, hs, ⟨previous'⟩⟩ := ih
    have : Flat s := MorphismProperty.of_isPullback (P := @Flat) hs.flip inferInstance
    let J := I.comap s
    have hJ : J.IsEffectiveCartier := hI.comap s
    let t := Scheme.IdealSheafData.subschemeMap J I s (I.le_map_comap s)
    have ht : IsPullback J.subschemeι t s I.subschemeι := I.isPullback_comap_subschemeι s
    have hJclass : (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ =
        LineBundleClass.pullback j (LineBundleClass.pullback f H) := by
      rw [← hI.pullback_mk_toInvertibleSheaf hJ, ← LineBundleClass.pullback_inv, hclass,
        LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, hs.w]
    exact ⟨J.subscheme, J.subschemeι ≫ j, t, ht.flip.paste_vert hs,
      ⟨.cut previous' J hJ hJclass⟩⟩

/-- A polarized Cartier flag whose terminal scheme is isomorphic to the given
section by an isomorphism over the ambient scheme. -/
def HasPolarizedCartierFlag {A B : Scheme.{u}} (H : LineBundleClass A) (i : B ⟶ A)
    (n : ℕ) : Prop :=
  ∃ (B' : Scheme.{u}) (j : B' ⟶ A) (e : B' ≅ B),
    e.hom ≫ i = j ∧ Nonempty (PolarizedCartierFlag H B' j n)

theorem PolarizedCartierFlag.hasPolarizedCartierFlag {A B : Scheme.{u}}
    {H : LineBundleClass A} {i : B ⟶ A} {n : ℕ} (F : PolarizedCartierFlag H B i n) :
    HasPolarizedCartierFlag H i n :=
  ⟨B, i, .refl _, by simp, ⟨F⟩⟩

/-- Every chosen model of a flat pullback of a section has the pulled-back
polarized flag, up to isomorphism over the new ambient scheme. -/
theorem HasPolarizedCartierFlag.baseChange {A A' B D : Scheme.{u}}
    {H : LineBundleClass A} {i : B ⟶ A} {n : ℕ} (h : HasPolarizedCartierFlag H i n)
    (f : A' ⟶ A) [Flat f] {s : D ⟶ B} {j : D ⟶ A'} (hp : IsPullback s j i f) :
    HasPolarizedCartierFlag (LineBundleClass.pullback f H) j n := by
  obtain ⟨B', i', e, he, ⟨F⟩⟩ := h
  have hp' : IsPullback (s ≫ e.inv) j i' f := by
    refine hp.of_iso (.refl _) e.symm (.refl _) (.refl _) (by simp) (by simp) ?_ (by simp)
    simp [← he]
  obtain ⟨D', j', s', hq, ⟨F'⟩⟩ := F.exists_flat_baseChange f
  let ee := hq.isoPullback ≪≫ hp'.isoPullback.symm
  exact ⟨D', j', ee, by simp [ee], ⟨F'⟩⟩

open Scheme

/-- The weighted projection formula using arbitrary models of the two normalized
surface sections. The finite-flat map is allowed to be given on these models. -/
theorem weightedEulerIntersectionNumber_pullback_of_isomorphicSectionMaps
    {K : Type u} [Field K] {A B D : Scheme.{u}} [A.Over (Spec (.of K))]
    [A.IsProjectiveOver K] {H : LineBundleClass A} {i : B ⟶ A} {j : D ⟶ A} {n q : ℕ}
    (fi : HasPolarizedCartierFlag H i n) (fj : HasPolarizedCartierFlag H j n)
    [IsIntegral B] [IsIntegral D]
    [Smooth (i ≫ A ↘ Spec (.of K))] [Smooth (j ≫ A ↘ Spec (.of K))]
    (hB : topologicalKrullDim B ≤ 2) (hD : topologicalKrullDim D ≤ 2)
    (u : A ⟶ A) [u.IsOver (Spec (.of K))]
    (v : B ⟶ D) [IsFinite v] [Flat v]
    (hv : ∀ x, v.finrank x = q) (hcomm : i ≫ u = v ≫ j)
    (L M : LineBundleClass A) :
    weightedEulerIntersectionNumber K H (LineBundleClass.pullback u L)
      (LineBundleClass.pullback u M) n =
        (q : ℤ) * weightedEulerIntersectionNumber K H L M n := by
  obtain ⟨B', i', ei, hi, ⟨fi'⟩⟩ := fi
  obtain ⟨D', j', ej, hj, ⟨fj'⟩⟩ := fj
  have : IsIntegral B' := IsIntegral.of_isIso ei.inv
  have : IsIntegral D' := IsIntegral.of_isIso ej.inv
  have : Smooth (i' ≫ A ↘ Spec (.of K)) := by
    rw [← hi, Category.assoc]
    infer_instance
  have : Smooth (j' ≫ A ↘ Spec (.of K)) := by
    rw [← hj, Category.assoc]
    infer_instance
  let v' := ei.hom ≫ v ≫ ej.inv
  have hv' (x : D') : v'.finrank x = q := by
    obtain ⟨y, rfl⟩ := ej.inv.surjective x
    rw [show v' = ei.hom ≫ v ≫ ej.inv from rfl, Hom.finrank_comp_left_of_isIso,
      Hom.finrank_comp_right_of_isIso, hv]
  have hcomm' : i' ≫ u = v' ≫ j' := by
    simp [v', ← hi, ← hj, hcomm]
  have : IsFinite v' := inferInstanceAs (IsFinite (ei.hom ≫ v ≫ ej.inv))
  have : Flat v' := inferInstanceAs (Flat (ei.hom ≫ v ≫ ej.inv))
  exact weightedEulerIntersectionNumber_pullback_of_sectionMap K fi' fj'
    (ei.hom.topologicalKrullDim_le.trans hB) (ej.hom.topologicalKrullDim_le.trans hD)
    u v' hv' hcomm' L M

end

end GonalityDensity

#print axioms GonalityDensity.PolarizedCartierFlag.exists_flat_baseChange

#print axioms GonalityDensity.HasPolarizedCartierFlag.baseChange
#print axioms GonalityDensity.weightedEulerIntersectionNumber_pullback_of_isomorphicSectionMaps

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {k K : Type u} [Field k] [Field K] {C A B : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (b : B ⟶ Spec (.of K)) (i : B ⟶ pullback a g) (hi : i ≫ pullback.snd a g = b)
  (p : ℕ) [Fact p.Prime] [CharP k p] (e : ℕ) (he : Nat.card k = p ^ e)

local notation "S_K" => (Spec (CommRingCat.of K) : Scheme)
local notation "σ" => (Scheme.iterateFrobenius S_K p
  (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e)

/-- The conjugate of a geometric curve morphism in the base change of a finite-field
scheme, viewed once again in the same target under its finite-field twist identification. -/
def frobeniusConjugateCurveSection : pullback b σ ⟶ pullback a g :=
  pullback.map b σ (pullback.snd a g) σ i (𝟙 _) (𝟙 _) (by simp [hi]) (by simp) ≫
    (a.qPowerFrobeniusTwistBaseChangeIso p e he g).hom

@[reassoc (attr := simp)]
theorem frobeniusConjugateCurveSection_snd :
    frobeniusConjugateCurveSection a g b i hi p e he ≫ pullback.snd a g = pullback.snd b σ := by
  simp [frobeniusConjugateCurveSection]

/-- The semilinear automorphism of the geometric second factor induced by Frobenius
on the extension field. For the Cartesian statement this map can be used even if
the extension field is imperfect. -/
def geometricFrobeniusScalars : pullback a g ⟶ pullback a g :=
  (a.qPowerFrobeniusTwistBaseChangeIso p e he g).inv ≫ pullback.fst (pullback.snd a g) σ

@[reassoc (attr := simp)]
theorem geometricFrobeniusScalars_fst :
    geometricFrobeniusScalars a g p e he ≫ pullback.fst a g = pullback.fst a g := by
  simp [geometricFrobeniusScalars]

/-- Conjugation of a geometric curve section is the pullback along the ambient
semilinear Frobenius map. -/
theorem isPullback_frobeniusConjugateCurveSection :
    IsPullback (frobeniusConjugateCurveSection a g b i hi p e he) (pullback.fst b σ)
      (geometricFrobeniusScalars a g p e he) i := by
  let E := a.qPowerFrobeniusTwistBaseChangeIso p e he g
  have h := Over.isPullback_pullback_map_left σ
    (Over.homMk (U := Over.mk b) (V := Over.mk (pullback.snd a g)) i hi)
  refine h.of_iso (.refl _) E (.refl _) (.refl _) ?_ ?_ ?_ (by simp)
  · simp [frobeniusConjugateCurveSection, E]
    apply pullback.hom_ext <;> simp
  · simp
  · simp [geometricFrobeniusScalars, E]

/-- The original section followed by the finite-field Frobenius factors through the
relative Frobenius of the section and its conjugate immersion. -/
theorem geometricCurveSection_frobenius_conjugate :
    i ≫ geometricQPowerFrobenius a g e he =
      b.iterateRelativeFrobenius p
        (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e ≫
          frobeniusConjugateCurveSection a g b i hi p e he := by
  rw [geometricQPowerFrobenius, a.qPowerFrobenius_baseChange p e he g]
  exact (b.iterateRelativeFrobenius_naturality_assoc _ _ i hi e _).symm

variable (c : C ⟶ Spec (.of K))

/-- Product of the identity of C with a geometric curve morphism into the second factor. -/
def productGeometricCurveSection : pullback c b ⟶ pullback c (pullback.snd a g) :=
  pullback.map c b c (pullback.snd a g) (𝟙 _) i (𝟙 _) (by simp) (by simp [hi])

/-- The product section is the pullback of the original section along the second
projection of the ambient product. -/
theorem isPullback_productGeometricCurveSection :
    IsPullback (productGeometricCurveSection a g b i hi c) (pullback.snd c b)
      (pullback.snd c (pullback.snd a g)) i := by
  have hC : IsPullback c (𝟙 C) (𝟙 (Spec (.of K))) c :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have hs := IsPullback.pullback_map_fst (pX := pullback.snd a g) (pX' := b)
    (iX := i) (by simpa using hi.symm) hC
  refine hs.of_iso (pullbackSymmetry b c) (pullbackSymmetry (pullback.snd a g) c)
    (.refl _) (.refl _) ?_ (by simp) (by simp) (by simp)
  apply pullback.hom_ext <;> simp [productGeometricCurveSection]

variable (τ : C ⟶ C) (hτ : τ ≫ c = c)

/-- The map from a geometric curve section to its conjugate, using the relative Frobenius
on that curve and the given endomorphism on C. -/
def productRelativeFrobeniusCurve : pullback c b ⟶ pullback c (pullback.snd b σ) :=
  pullback.map c b c (pullback.snd b σ) τ
    (b.iterateRelativeFrobenius p
      (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e)
    (𝟙 _) (by simp [hτ]) (by simp)

/-- The square between the two geometric product sections and the actual twisted
finite-field Frobenius on the full product. -/
theorem productGeometricCurveSection_frobenius_conjugate :
    productGeometricCurveSection a g b i hi c ≫
      twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
        hτ (geometricQPowerFrobenius_snd a g e he) =
    productRelativeFrobeniusCurve g b p e c τ hτ ≫
      productGeometricCurveSection a g (pullback.snd b σ)
        (frobeniusConjugateCurveSection a g b i hi p e he)
        (frobeniusConjugateCurveSection_snd a g b i hi p e he) c := by
  apply pullback.hom_ext
  · simp [productGeometricCurveSection, twistedProductEndomorphism, productRelativeFrobeniusCurve]
  · simpa [productGeometricCurveSection, twistedProductEndomorphism, productRelativeFrobeniusCurve]
      using congrArg (pullback.snd c b ≫ ·)
        (geometricCurveSection_frobenius_conjugate a g b i hi p e he)

include he in
/-- The relative Frobenius on a smooth curve has degree q after taking its product
with an automorphism of C. -/
theorem productRelativeFrobeniusCurve_finite_flat_rank [SmoothOfRelativeDimension 1 b] [IsIso τ] :
    IsFinite (productRelativeFrobeniusCurve g b p e c τ hτ) ∧
    Flat (productRelativeFrobeniusCurve g b p e c τ hτ) ∧
    ∀ y, (productRelativeFrobeniusCurve g b p e c τ hτ).finrank y = Nat.card k := by
  let F := b.iterateRelativeFrobenius p
    (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e
  have hF : F ≫ pullback.snd b σ = b := by simp [F]
  have hC : IsPullback c τ (𝟙 S_K) c := IsPullback.of_vert_isIso ⟨by simp [hτ]⟩
  have hswap := IsPullback.pullback_map_fst (pX := pullback.snd b σ) (pY := c)
    (pX' := b) (pY' := c) (iX := F) (by simpa using hF.symm) hC
  have hpb : IsPullback (productRelativeFrobeniusCurve g b p e c τ hτ)
      (pullback.snd c b) (pullback.snd c (pullback.snd b σ)) F := by
    refine hswap.of_iso (pullbackSymmetry b c) (pullbackSymmetry (pullback.snd b σ) c)
      (.refl _) (.refl _) ?_ (by simp) (by simp) (by simp)
    apply pullback.hom_ext <;> simp [productRelativeFrobeniusCurve, F]
  have h := iterateRelativeFrobenius_finite_flat_rank b p 1
    (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e
  refine ⟨MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip h.1,
    MorphismProperty.of_isPullback (P := @Flat) hpb.flip h.2.1, fun y ↦ ?_⟩
  have : IsFinite F := h.1
  have : Flat F := h.2.1
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb.flip y).trans (by
    simpa [he] using h.2.2 (pullback.snd c (pullback.snd b σ) y))

end

end GonalityDensity

#print axioms GonalityDensity.productGeometricCurveSection_frobenius_conjugate
#print axioms GonalityDensity.productRelativeFrobeniusCurve_finite_flat_rank

#print axioms GonalityDensity.isPullback_frobeniusConjugateCurveSection
#print axioms GonalityDensity.isPullback_productGeometricCurveSection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

variable {k K : Type u} [Field k] [Field K] {C A B : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (b : B ⟶ Spec (.of K)) (i : B ⟶ pullback a g) (hi : i ≫ pullback.snd a g = b)
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] (e : ℕ) (he : Nat.card k = p ^ e)
  (c : C ⟶ Spec (.of K))

local notation "σ" => (Scheme.iterateFrobenius (Spec (CommRingCat.of K)) p
  (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e)

theorem flat_geometricFrobeniusScalars : Flat (geometricFrobeniusScalars a g p e he) := by
  have : Flat σ := by
    rw [← Scheme.Spec_map_iterateFrobenius (p := p) K e]
    let φ := _root_.iterateFrobenius K p e
    let : Algebra K K := φ.toAlgebra
    exact Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  unfold geometricFrobeniusScalars
  infer_instance

local notation "Xₛ" => (pullback c (pullback.snd a g) : Scheme)
local notation "Yₛ" => (pullback c b : Scheme)
local notation "Tₛ" => (pullback c (pullback.snd b σ) : Scheme)
local notation "xstr" => (pullback.fst c (pullback.snd a g) ≫ c)

include hi in
/-- Weighted Frobenius scaling from a smooth complete-intersection curve chosen after
an arbitrary field extension of the finite field. Only the polarization descends.
The Frobenius-conjugate flag and the product flags are constructed by flat base change. -/
theorem weightedEulerIntersectionNumber_twisted_qPowerFrobenius
    (H : LineBundleClass A) (n : ℕ)
    (flag : HasPolarizedCartierFlag (LineBundleClass.pullback (pullback.fst a g) H) i n)
    [Flat c] [SmoothOfRelativeDimension 1 b]
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    [IsIntegral Yₛ] [IsIntegral Tₛ]
    [Smooth (pullback.fst c b ≫ c)] [Smooth (pullback.fst c (pullback.snd b σ) ≫ c)]
    (hY : topologicalKrullDim Yₛ ≤ 2) (hT : topologicalKrullDim Tₛ ≤ 2)
    (hproj : letI : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
             Scheme.IsProjectiveOver K (X := Xₛ))
    (L M : LineBundleClass Xₛ) :
    letI : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
    letI : Scheme.IsProjectiveOver K (X := Xₛ) := hproj
    let Hₓ := LineBundleClass.pullback (pullback.snd c (pullback.snd a g) ≫ pullback.fst a g) H
    let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
      hτ (geometricQPowerFrobenius_snd a g e he)
    weightedEulerIntersectionNumber K Hₓ (LineBundleClass.pullback f L)
      (LineBundleClass.pullback f M) n =
      (Nat.card k : ℤ) * weightedEulerIntersectionNumber K Hₓ L M n := by
  let : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
  let : Scheme.IsProjectiveOver K (X := Xₛ) := hproj
  let π := pullback.snd c (pullback.snd a g)
  let Hₐ := LineBundleClass.pullback (pullback.fst a g) H
  let Hₓ := LineBundleClass.pullback π Hₐ
  let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
    hτ (geometricQPowerFrobenius_snd a g e he)
  let fY := productRelativeFrobeniusCurve g b p e c τ hτ
  let jY := productGeometricCurveSection a g b i hi c
  let iT := frobeniusConjugateCurveSection a g b i hi p e he
  let hiT := frobeniusConjugateCurveSection_snd a g b i hi p e he
  let jT := productGeometricCurveSection a g (pullback.snd b σ) iT hiT c
  let ρ := geometricFrobeniusScalars a g p e he
  have : Flat π := inferInstanceAs (Flat (pullback.snd c (pullback.snd a g)))
  have hFlagY : HasPolarizedCartierFlag Hₓ jY n :=
    flag.baseChange π (isPullback_productGeometricCurveSection a g b i hi c).flip
  have : Flat ρ := flat_geometricFrobeniusScalars a g p e he
  have hFlagT₀ : HasPolarizedCartierFlag Hₐ iT n := by
    have ht := flag.baseChange ρ (isPullback_frobeniusConjugateCurveSection a g b i hi p e he).flip
    simpa only [ρ, Hₐ, LineBundleClass.pullback_comp, geometricFrobeniusScalars_fst] using ht
  have hFlagT : HasPolarizedCartierFlag Hₓ jT n :=
    hFlagT₀.baseChange π (isPullback_productGeometricCurveSection a g _ iT hiT c).flip
  have : Smooth (jY ≫ Xₛ ↘ Spec (.of K)) := by
    change Smooth (jY ≫ xstr)
    have hEq : jY ≫ xstr = pullback.fst c b ≫ c := by
      simp [jY, productGeometricCurveSection]
    rw [hEq]
    infer_instance
  have : Smooth (jT ≫ Xₛ ↘ Spec (.of K)) := by
    change Smooth (jT ≫ xstr)
    have hEq : jT ≫ xstr = pullback.fst c (pullback.snd b σ) ≫ c := by
      simp [jT, productGeometricCurveSection]
    rw [hEq]
    infer_instance
  have : f.IsOver (Spec (.of K)) := ⟨by
    change f ≫ xstr = xstr
    simp [f, twistedProductEndomorphism, hτ]⟩
  have h := productRelativeFrobeniusCurve_finite_flat_rank g b p e he c τ hτ
  have : IsFinite fY := h.1
  have : Flat fY := h.2.1
  have hcomm : jY ≫ f = fY ≫ jT :=
    productGeometricCurveSection_frobenius_conjugate a g b i hi p e he c τ hτ
  simpa only [Hₓ, Hₐ, π, LineBundleClass.pullback_comp] using
    weightedEulerIntersectionNumber_pullback_of_isomorphicSectionMaps
      hFlagY hFlagT hY hT f fY h.2.2 hcomm L M

end

end GonalityDensity

#print axioms GonalityDensity.flat_geometricFrobeniusScalars
#print axioms GonalityDensity.weightedEulerIntersectionNumber_twisted_qPowerFrobenius

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

open Scheme

/-- The surface intersection computed on an isomorphic model of a polarized flag
agrees with the weighted Euler intersection. -/
theorem HasPolarizedCartierFlag.classIntersectionNumber_eq_weightedEuler
    {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))]
    [X.IsProjectiveOver K] [Y.Over (Spec (.of K))]
    {H : LineBundleClass X} {j : Y ⟶ X} [j.IsOver (Spec (.of K))]
    {n : ℕ} (flag : HasPolarizedCartierFlag H j n)
    (hdim : topologicalKrullDim Y ≤ 2) (L M : LineBundleClass X) :
    Chow.classIntersectionNumber K Y (LineBundleClass.pullback j L)
      (LineBundleClass.pullback j M) = weightedEulerIntersectionNumber K H L M n := by
  obtain ⟨T, i, E, hEi, ⟨cut⟩⟩ := flag
  let : T.Over (Spec (.of K)) := ⟨i ≫ X ↘ Spec (.of K)⟩
  have : E.hom.IsOver (Spec (.of K)) := ⟨by
    change E.hom ≫ Y ↘ Spec (.of K) = i ≫ X ↘ Spec (.of K)
    rw [← hEi, Category.assoc, comp_over j]⟩
  have hp (N : LineBundleClass Y) :
      LineBundleClass.eulerCharBelow K (LineBundleClass.pullback E.hom N) 3 =
        LineBundleClass.eulerCharBelow K N 3 := by
    obtain ⟨F, rfl⟩ := LineBundleClass.mk_surjective N
    simp only [LineBundleClass.pullback_mk, LineBundleClass.eulerCharBelow_mk,
      InvertibleSheaf.pullback_obj_obj]
    exact E.hom.eulerCharBelow_pullback_of_isIso K F.obj 3
  have hp₁ : LineBundleClass.eulerCharBelow K (1 : LineBundleClass T) 3 =
      LineBundleClass.eulerCharBelow K (1 : LineBundleClass Y) 3 := by
    simpa only [LineBundleClass.pullback_one] using hp 1
  have hpull (A B : LineBundleClass Y) :
      Chow.classIntersectionNumber K T (LineBundleClass.pullback E.hom A)
        (LineBundleClass.pullback E.hom B) = Chow.classIntersectionNumber K Y A B := by
    simp only [Chow.classIntersectionNumber_eq, hp₁,
      ← LineBundleClass.pullback_inv, ← LineBundleClass.pullback_mul, hp]
  rw [← cut.classIntersectionNumber_eq_weightedEuler K (E.hom.topologicalKrullDim_le.trans hdim)]
  simpa only [LineBundleClass.pullback_comp, hEi] using
    (hpull (LineBundleClass.pullback j L) (LineBundleClass.pullback j M)).symm

variable {k K : Type u} [Field k] [Field K] {C A B : Scheme.{u}}
  (a : A ⟶ Spec (.of k)) (g : Spec (.of K) ⟶ Spec (.of k))
  (b : B ⟶ Spec (.of K)) (i : B ⟶ pullback a g) (hi : i ≫ pullback.snd a g = b)
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] (e : ℕ) (he : Nat.card k = p ^ e)
  (c : C ⟶ Spec (.of K))

local notation "σ" => (Scheme.iterateFrobenius (Spec (CommRingCat.of K)) p
  (natCast_eq_zero_of_hom g (natCast_spec_eq_zero (CommRingCat.of k))) e)
local notation "Xₛ" => (pullback c (pullback.snd a g) : Scheme)
local notation "Yₛ" => (pullback c b : Scheme)
local notation "Tₛ" => (pullback c (pullback.snd b σ) : Scheme)
local notation "xstr" => (pullback.fst c (pullback.snd a g) ≫ c)
local notation "ystr" => (pullback.fst c b ≫ c)

private theorem geometricSectionFactorial (hY : topologicalKrullDim Yₛ ≤ 2)
    [Smooth ystr] (y : Yₛ) : UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) := by
  have : IsRegular Yₛ := IsRegular.of_smooth (pullback.fst c b ≫ c)
  exact IsRegular.uniqueFactorizationMonoid_stalk y
    (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hY))

include hi in
private theorem geometricProductFlag (H : LineBundleClass A) (n : ℕ)
    (flag : HasPolarizedCartierFlag (LineBundleClass.pullback (pullback.fst a g) H) i n)
    [Flat c] :
    HasPolarizedCartierFlag
      (LineBundleClass.pullback (pullback.snd c (pullback.snd a g) ≫ pullback.fst a g) H)
      (productGeometricCurveSection a g b i hi c) n := by
  simpa only [LineBundleClass.pullback_comp] using
    flag.baseChange (pullback.snd c (pullback.snd a g))
      (isPullback_productGeometricCurveSection a g b i hi c).flip

private theorem geometricProductSection_over
    [Scheme.Over Xₛ (Spec (.of K))] [Scheme.Over Yₛ (Spec (.of K))]
    (hX : Xₛ ↘ Spec (.of K) = xstr) (hY : Yₛ ↘ Spec (.of K) = ystr) :
    (productGeometricCurveSection a g b i hi c).IsOver (Spec (.of K)) := by
  constructor
  rw [hX, hY]
  simp [productGeometricCurveSection]

include hi in
private theorem geometricProductSection_projective (H : LineBundleClass A) (n : ℕ)
    (flag : HasPolarizedCartierFlag (LineBundleClass.pullback (pullback.fst a g) H) i n)
    [Flat c]
    (hproj : letI : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
             Scheme.IsProjectiveOver K (X := Xₛ)) :
    letI : Scheme.Over Yₛ (Spec (.of K)) := ⟨ystr⟩
    Scheme.IsProjectiveOver K (X := Yₛ) := by
  let : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
  let : Scheme.IsProjectiveOver K (X := Xₛ) := hproj
  let : Scheme.Over Yₛ (Spec (.of K)) := ⟨ystr⟩
  let j := productGeometricCurveSection a g b i hi c
  have : j.IsOver (Spec (.of K)) := geometricProductSection_over a g b i hi c rfl rfl
  obtain ⟨W, t, E, ht, ⟨F⟩⟩ := geometricProductFlag a g b i hi c H n flag
  have : IsClosedImmersion t := F.isClosedImmersion
  have : IsClosedImmersion j := by
    change E.hom ≫ j = t at ht
    rw [← E.inv_hom_id_assoc j, ht]
    infer_instance
  exact Scheme.IsProjectiveOver.of_isClosedImmersion K j

/-- Frobenius scales the sliced real Picard pairing even when the smooth curve section
is chosen after extension of the finite ground field. -/
theorem realSlicedIntersectionForm_twisted_qPowerFrobenius_geometric
    (H : LineBundleClass A) (n : ℕ)
    (flag : HasPolarizedCartierFlag (LineBundleClass.pullback (pullback.fst a g) H) i n)
    [Flat c] [SmoothOfRelativeDimension 1 b]
    (τ : C ⟶ C) [IsIso τ] (hτ : τ ≫ c = c)
    [IsIntegral Yₛ] [IsIntegral Tₛ]
    [Smooth ystr] [Smooth (pullback.fst c (pullback.snd b σ) ≫ c)]
    (hY : topologicalKrullDim Yₛ ≤ 2) (hT : topologicalKrullDim Tₛ ≤ 2)
    (hproj : letI : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
             Scheme.IsProjectiveOver K (X := Xₛ))
    (L M : RealPicard Xₛ) :
    letI : Scheme.Over Yₛ (Spec (.of K)) := ⟨ystr⟩
    letI : Scheme.IsProjectiveOver K (X := Yₛ) :=
      geometricProductSection_projective a g b i hi c H n flag hproj
    letI : ∀ y : Yₛ, UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) :=
      geometricSectionFactorial b c hY
    let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
      hτ (geometricQPowerFrobenius_snd a g e he)
    let j := productGeometricCurveSection a g b i hi c
    realSlicedIntersectionForm K j hY (realPicardPullback f L) (realPicardPullback f M) =
      (Nat.card k : ℝ) * realSlicedIntersectionForm K j hY L M := by
  let : Scheme.Over Xₛ (Spec (.of K)) := ⟨xstr⟩
  let : Scheme.IsProjectiveOver K (X := Xₛ) := hproj
  let : Scheme.Over Yₛ (Spec (.of K)) := ⟨ystr⟩
  let : Scheme.IsProjectiveOver K (X := Yₛ) :=
      geometricProductSection_projective a g b i hi c H n flag hproj
  let : ∀ y : Yₛ, UniqueFactorizationMonoid ((Yₛ).presheaf.stalk y) :=
    geometricSectionFactorial b c hY
  let j := productGeometricCurveSection a g b i hi c
  let f := twistedProductEndomorphism c (pullback.snd a g) τ (geometricQPowerFrobenius a g e he)
    hτ (geometricQPowerFrobenius_snd a g e he)
  have : j.IsOver (Spec (.of K)) := geometricProductSection_over a g b i hi c rfl rfl
  have flagY : HasPolarizedCartierFlag
      (LineBundleClass.pullback (pullback.snd c (pullback.snd a g) ≫ pullback.fst a g) H)
      j n := geometricProductFlag a g b i hi c H n flag
  refine realSlicedIntersectionForm_pullback K j hY f (Nat.card k) (fun P Q ↦ ?_) L M
  simp only [slicedIntersectionForm_apply, flagY.classIntersectionNumber_eq_weightedEuler hY]
  exact weightedEulerIntersectionNumber_twisted_qPowerFrobenius
    a g b i hi p e he c H n flag τ hτ hY hT hproj P Q

end

end GonalityDensity

#print axioms GonalityDensity.HasPolarizedCartierFlag.classIntersectionNumber_eq_weightedEuler
#print axioms GonalityDensity.realSlicedIntersectionForm_twisted_qPowerFrobenius_geometric
