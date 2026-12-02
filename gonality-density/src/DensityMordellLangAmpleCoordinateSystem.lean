import DensityMordellLangAmpleAffineGenerators
import DensityMordellLangSectionProjectiveMap

/-!
# Finite projective coordinates for an ample power

Choose finite algebra generators on each affine denominator chart,
then extend every generator after increasing the common power. The
resulting normalized evaluations are surjective on those charts.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)

private theorem finiteType_openBaseRingHom [LocallyOfFiniteType (X ↘ S)]
    (U : X.Opens) (hU : IsAffineOpen U) :
    ((X.baseRingToStructurePresheaf k).app (op U)).hom.FiniteType := by
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  exact (X ↘ S).finiteType_ΓSpecIso_inv_comp_appLE hU

private theorem surjective_coordEval_congr (L : InvertibleSheaf X) {I : Type u}
    (s : I → Γ(L.obj, ⊤)) (i : I) {U : X.Opens} (hU : U = L.obj.nonvanishingLocus (s i)) :
    Function.Surjective (sectionRatioEval (k := k) L s i hU.le) →
      Function.Surjective (sectionRatioEval (k := k) L s i le_rfl) := by
  subst U
  exact id

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Some positive power admits finitely many sections whose distinguished affine
nonvanishing charts cover the scheme and whose chart evaluations are surjective. -/
theorem exists_ample_power_coordinate_system
    [LocallyOfFiniteType (X ↘ S)] [CompactSpace X] [QuasiSeparatedSpace X]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (r : ℕ) (_ : 0 < r) (B : InvertibleSheaf X)
      (_ : LineBundleClass.mk B = LineBundleClass.mk L ^ r)
      (I : Type u) (_ : Fintype I) (s : I → Γ(B.obj, ⊤)) (J : Type u) (c : J → I),
      (⨆ j, B.obj.nonvanishingLocus (s (c j))) = ⊤ ∧
      (∀ j, IsAffineOpen (B.obj.nonvanishingLocus (s (c j)))) ∧
      (∀ j, Function.Surjective (sectionRatioEval (k := k) B s (c j) le_rfl)) := by
  classical
  obtain ⟨r, hr, T, hT, hCover⟩ := exists_finset_affine_cover_of_ample L hL
  let M : InvertibleSheaf X := TauCeti.tensorPow L r
  let U (t : T) : X.Opens := (TauCeti.tensorPow L r).obj.nonvanishingLocus
    (t.val : Γ((TauCeti.tensorPow L r).obj, ⊤))
  letI (t : T) : Algebra k Γ(X, U t) := ((X.baseRingToStructurePresheaf k).app (op (U t))).hom.toAlgebra
  have hGen (t : T) : ∃ Z : Finset Γ(X, U t),
      Algebra.adjoin k (Z : Set Γ(X, U t)) = ⊤ := by
    have hf : Algebra.FiniteType k Γ(X, U t) := RingHom.finiteType_algebraMap.mp
      (finiteType_openBaseRingHom (k := k) (U t) (hT t.val t.property))
    exact hf.out
  choose Z hZ using hGen
  let D := Σ t : T, Z t
  have hExt (p : D) : ∃ q₀ : ℕ, ∀ q ≥ q₀, ∀ hq : 0 < q,
      ∃ w : Γ((TauCeti.tensorPow M q).obj, ⊤),
        sectionRatio (TauCeti.tensorPow M q) (linePowerSection M p.1.val q) w
          (by rw [nonvanishingLocus_linePowerSection M p.1.val hq]) = p.2.val :=
    Filter.eventually_atTop.mp (eventually_exists_sectionRatio_eq M p.1.val p.2.val)
  choose q₀ hq₀ using hExt
  let q := max 1 (∑ p : D, q₀ p)
  have hq : 0 < q := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hq' (p : D) : q₀ p ≤ q := (Finset.single_le_sum (f := q₀)
    (fun p _ => Nat.zero_le _) (Finset.mem_univ p)).trans (le_max_right _ _)
  choose v hv using fun p : D => hq₀ p q (hq' p) hq
  let B : InvertibleSheaf X := TauCeti.tensorPow M q
  let d (t : T) : Γ(B.obj, ⊤) := linePowerSection M t.val q
  let s : T ⊕ D → Γ(B.obj, ⊤) := Sum.elim d v
  let V (i : T ⊕ D) : X.Opens :=
    (TauCeti.tensorPow M q).obj.nonvanishingLocus (U := ⊤) (s i)
  have hU (t : T) : U t = V (Sum.inl t) :=
    (nonvanishingLocus_linePowerSection M t.val hq).symm
  have hSurj (t : T) : Function.Surjective (sectionRatioEval (k := k) B s (Sum.inl t) le_rfl) := by
    apply surjective_coordEval_congr (k := k) B s (Sum.inl t) (hU t)
    let a (i : T ⊕ D) := sectionRatio B (s (Sum.inl t)) (s i) (hU t).le
    change Function.Surjective (MvPolynomial.aeval (R := k) a)
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    apply top_unique
    rw [← hZ t]
    apply Algebra.adjoin_mono
    intro r hr
    exact ⟨Sum.inr ⟨t, ⟨r, hr⟩⟩, hv ⟨t, ⟨r, hr⟩⟩⟩
  have hCover' : (⨆ t : T, V (Sum.inl t)) = ⊤ := by
    simp_rw [← hU]
    exact hCover
  have hClass : LineBundleClass.mk B = LineBundleClass.mk L ^ (r * q) := by
    simp only [B, M, LineBundleClass.mk_tensorPow, pow_mul]
  refine ⟨r * q, Nat.mul_pos hr hq, B, hClass, T ⊕ D, inferInstance, s, T, Sum.inl,
    hCover', ?_, hSurj⟩
  intro t
  change IsAffineOpen (V (Sum.inl t))
  rw [← hU]
  exact hT t.val t.property

end
end GonalityDensity

#print axioms GonalityDensity.exists_ample_power_coordinate_system
