import DensityMordellLangAuxiliaryCompatibilityChart
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity
universe u v
noncomputable section

/-- Finitely many values in a principal localization have a common power
denominator. -/
theorem exists_clear_finite_away_denominators {R S I : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Finite I] (g : R) [IsLocalization.Away g S] (a : I → S) :
    ∃ b : ℕ, ∃ A : I → R, ∀ i, algebraMap R S (A i) = a i * (algebraMap R S g) ^ b := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hh (i : I) := IsLocalization.surj (Submonoid.powers g) (a i)
  choose h hs using hh
  have hPow (i : I) : ∃ n : ℕ, g ^ n = (h i).2.val := (h i).2.property
  choose n hn using hPow
  let b := ∑ i, n i
  have hb (i : I) : n i ≤ b :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  refine ⟨b, fun i => (h i).1 * g ^ (b - n i), fun i => ?_⟩
  have hi := hs i
  rw [← hn i, map_pow] at hi
  rw [map_mul, map_pow, ← hi, mul_assoc, ← pow_add, Nat.add_sub_of_le (hb i)]

/-- Clearing a common power denominator from each finite family preserves
the cross-product test in any faithful image of the pre-localization ring. -/
theorem exists_tensorCrossProducts_cleared {R S T I : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Finite I]
    (g : R) [IsLocalization.Away g S] (hR : Function.Injective (algebraMap R S))
    (ρ : R →+* T) (hρ : Function.Injective ρ) (a c : I → S) :
    ∃ (m n : ℕ) (A C : I → R),
      (∀ i, algebraMap R S (A i) = a i * (algebraMap R S g) ^ m) ∧
      (∀ i, algebraMap R S (C i) = c i * (algebraMap R S g) ^ n) ∧
      ((∀ i j, a i * c j = a j * c i) ↔
        ∀ i j, ρ (A i) * ρ (C j) = ρ (A j) * ρ (C i)) := by
  obtain ⟨m, A, ha⟩ := exists_clear_finite_away_denominators g a
  obtain ⟨n, C, hc⟩ := exists_clear_finite_away_denominators g c
  have hg : IsUnit (algebraMap R S g) :=
    IsLocalization.map_units S (⟨g, ⟨1, pow_one _⟩⟩ : Submonoid.powers g)
  have hu := (hg.pow m).mul (hg.pow n)
  refine ⟨m, n, A, C, ha, hc, ?_⟩
  have hEq (i j : I) : algebraMap R S (A i * C j) =
      (a i * c j) * ((algebraMap R S g) ^ m * (algebraMap R S g) ^ n) := by
    rw [map_mul, ha, hc]; ac_rfl
  constructor
  · intro h i j
    rw [← map_mul, ← map_mul]
    apply congrArg ρ
    apply hR
    rw [hEq, hEq, h i j]
  · intro h i j
    have hh := h i j
    rw [← map_mul, ← map_mul] at hh
    have h' := congrArg (algebraMap R S) (hρ hh)
    rw [hEq, hEq] at h'
    exact hu.mul_left_inj.mp h'


/-- The clearing powers can be fixed for a finite numerator basis and a
finite frame before choosing any coefficients of the numerator tuple. -/
theorem exists_tensorCrossProducts_cleared_linearCombinations {k R S T I J : Type*}
    [Field k] [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra k R] [Algebra k S] [IsScalarTower k R S] [Finite I] [Fintype J]
    (g : R) [IsLocalization.Away g S] (hR : Function.Injective (algebraMap R S))
    (ρ : R →+* T) (hρ : Function.Injective ρ) (a : J → S) (c : I → S) :
    ∃ (m n : ℕ) (A : J → R) (C : I → R),
      (∀ j, algebraMap R S (A j) = a j * (algebraMap R S g) ^ m) ∧
      (∀ i, algebraMap R S (C i) = c i * (algebraMap R S g) ^ n) ∧
      ∀ x : I → J → k,
        let a' (i : I) := ∑ j, algebraMap k S (x i j) * a j
        let A' (i : I) := ∑ j, algebraMap k R (x i j) * A j
        (∀ i j, a' i * c j = a' j * c i) ↔
          (∀ i j, ρ (A' i) * ρ (C j) = ρ (A' j) * ρ (C i)) := by
  obtain ⟨m, A, ha⟩ := exists_clear_finite_away_denominators g a
  obtain ⟨n, C, hc⟩ := exists_clear_finite_away_denominators g c
  have hg : IsUnit (algebraMap R S g) :=
    IsLocalization.map_units S (⟨g, ⟨1, pow_one _⟩⟩ : Submonoid.powers g)
  have hu := (hg.pow m).mul (hg.pow n)
  refine ⟨m, n, A, C, ha, hc, fun x => ?_⟩
  let a' (i : I) := ∑ j, algebraMap k S (x i j) * a j
  let A' (i : I) := ∑ j, algebraMap k R (x i j) * A j
  have ha' (i : I) : algebraMap R S (A' i) = a' i * (algebraMap R S g) ^ m := by
    simp only [A', a', map_sum, map_mul, ha, Finset.sum_mul, ← mul_assoc,
      ← IsScalarTower.algebraMap_apply k R S]
  have hEq (i j : I) : algebraMap R S (A' i * C j) =
      (a' i * c j) * ((algebraMap R S g) ^ m * (algebraMap R S g) ^ n) := by
    rw [map_mul, ha', hc]; ac_rfl
  change (∀ i j, a' i * c j = a' j * c i) ↔
    (∀ i j, ρ (A' i) * ρ (C j) = ρ (A' j) * ρ (C i))
  constructor
  · intro h i j
    rw [← map_mul, ← map_mul]
    apply congrArg ρ
    apply hR
    rw [hEq, hEq, h i j]
  · intro h i j
    have hh := h i j
    rw [← map_mul, ← map_mul] at hh
    have h' := congrArg (algebraMap R S) (hρ hh)
    rw [hEq, hEq] at h'
    exact hu.mul_left_inj.mp h'

variable {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]

set_option backward.isDefEq.respectTransparency false in
/-- A principal open inside the affine box trivializes the numerator and
frame lines, and the actual compatibility equations can be checked after
clearing denominators in the ring of the original box. -/
theorem exists_principalOpen_externalAuxiliaryCompatibility_cleared
    [IsIntegral Y] {I : Type v} [Finite I] {R : Type*} [CommRing R]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (p : I → Γ(M.obj, ⊤)) (q : I → Γ(E.obj, ⊤))
    {W : Y.Opens} (hW : IsAffineOpen W) (hgen : genericPoint Y ∈ W)
    (ρ : Γ(Y,W) →+* R) (hρ : Function.Injective ρ) :
    ∃ g : Γ(Y,W), let U := Y.basicOpen g
      ∃ (hU : genericPoint Y ∈ U) (bE : Γ(E.obj,U)) (bM : Γ(M.obj,U))
        (hE : U ≤ E.obj.nonvanishingLocus bE) (hM : U ≤ M.obj.nonvanishingLocus bM)
        (m n : ℕ) (A C : I → Γ(Y,W)),
        let f := (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom
        (∀ i, f (A i) = lineChartValue E bE hE (q i) * (f g) ^ m) ∧
        (∀ i, f (C i) = lineChartValue M bM hM (p i) * (f g) ^ n) ∧
        (externalAuxiliaryCompatibility (k := k) F M E e p q = 0 ↔
          ∀ i j, ρ (A i) * ρ (C j) = ρ (A j) * ρ (C i)) := by
  obtain ⟨V₁, t₁, h₁⟩ := exists_mem_trivialization E.obj (genericPoint Y)
  obtain ⟨V₂, t₂, h₂⟩ := exists_mem_trivialization M.obj (genericPoint Y)
  have hs : ({genericPoint Y} : Set Y) ⊆ W := Set.singleton_subset_iff.mpr hgen
  have ht : ({genericPoint Y} : Set Y) ⊆ V₁ ⊓ V₂ := Set.singleton_subset_iff.mpr ⟨h₁,h₂⟩
  obtain ⟨g, hg, hV⟩ := hW.exists_basicOpen_superset_le (W := V₁ ⊓ V₂) (Set.finite_singleton _) hs ht
  let U := Y.basicOpen g
  have hU : genericPoint Y ∈ U := hg (Set.mem_singleton _)
  let : Nonempty U := ⟨⟨genericPoint Y, hU⟩⟩
  have := E.property
  have := M.property
  let i₁ : U ⟶ V₁ := homOfLE (hV.trans inf_le_left)
  let i₂ : U ⟶ V₂ := homOfLE (hV.trans inf_le_right)
  let bE := (trivializationCoordinate E.obj t₁ i₁).symm 1
  let bM := (trivializationCoordinate M.obj t₂ i₂).symm 1
  have hE : U ≤ E.obj.nonvanishingLocus bE := by
    rw [show E.obj.nonvanishingLocus bE = Y.basicOpen (1 : Γ(Y,U)) from
      (nonvanishingLocus_eq_basicOpen t₁ i₁ _).trans
        (congrArg Y.basicOpen ((trivializationCoordinate E.obj t₁ i₁).apply_symm_apply 1)),
      Scheme.basicOpen_one]
  have hM : U ≤ M.obj.nonvanishingLocus bM := by
    rw [show M.obj.nonvanishingLocus bM = Y.basicOpen (1 : Γ(Y,U)) from
      (nonvanishingLocus_eq_basicOpen t₂ i₂ _).trans
        (congrArg Y.basicOpen ((trivializationCoordinate M.obj t₂ i₂).apply_symm_apply 1)),
      Scheme.basicOpen_one]
  let i : U ⟶ W := homOfLE (Y.basicOpen_le g)
  have hR : Function.Injective (algebraMap Γ(Y,W) Γ(Y,U)) :=
    AlgebraicGeometry.map_injective_of_isIntegral Y i
  have := hW.isLocalization_basicOpen g
  obtain ⟨m,n,A,C,ha,hc,hcross⟩ := exists_tensorCrossProducts_cleared g hR ρ hρ
    (fun i => lineChartValue E bE hE (q i)) (fun i => lineChartValue M bM hM (p i))
  refine ⟨g,hU,bE,bM,hE,hM,m,n,A,C,ha,hc,?_⟩
  exact (externalAuxiliaryCompatibility_eq_zero_iff_tensorValues (k := k) F M E e p q hU
    (RingHom.id _) Function.injective_id bE bM hE hM).trans hcross


set_option backward.isDefEq.respectTransparency false in
/-- Fixed clearing powers for an actual numerator basis and a frame produce
a field-tensor test for every coefficient tuple on the basis. -/
theorem exists_principalOpen_externalAuxiliaryCompatibility_uniform
    [IsIntegral Y] {I J : Type v} [Finite I] [Fintype J] {R : Type*} [CommRing R]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (p : I → Γ(M.obj, ⊤)) (q : J → Γ(E.obj, ⊤))
    {W : Y.Opens} (hW : IsAffineOpen W) (hgen : genericPoint Y ∈ W)
    (ρ : Γ(Y,W) →+* R) (hρ : Function.Injective ρ) :
    ∃ g : Γ(Y,W), let U := Y.basicOpen g
      ∃ (hU : genericPoint Y ∈ U) (bE : Γ(E.obj,U)) (bM : Γ(M.obj,U))
        (hE : U ≤ E.obj.nonvanishingLocus bE) (hM : U ≤ M.obj.nonvanishingLocus bM)
        (m n : ℕ) (A : J → Γ(Y,W)) (C : I → Γ(Y,W)),
        let f := (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op).hom
        (∀ j, f (A j) = lineChartValue E bE hE (q j) * (f g) ^ m) ∧
        (∀ i, f (C i) = lineChartValue M bM hM (p i) * (f g) ^ n) ∧
        ∀ x : I → J → k,
          let a' (i : I) := ∑ j, ((Y.baseRingToStructurePresheaf k).app (op W)) (x i j) * A j
          externalAuxiliaryCompatibility (k := k) F M E e p (fun i => ∑ j, x i j • q j) = 0 ↔
            ∀ i j, ρ (a' i) * ρ (C j) = ρ (a' j) * ρ (C i) := by
  obtain ⟨g,hU,bE,bM,hE,hM,_,_,_,_,_,_,_⟩ :=
    exists_principalOpen_externalAuxiliaryCompatibility_cleared (k := k) F M E e p (fun _ => 0)
      hW hgen ρ hρ
  let U := Y.basicOpen g
  let i : U ⟶ W := homOfLE (Y.basicOpen_le g)
  let : Nonempty U := ⟨⟨genericPoint Y, hU⟩⟩
  let : Algebra k Γ(Y,W) := ((Y.baseRingToStructurePresheaf k).app (op W)).hom.toAlgebra
  let : Algebra k Γ(Y,U) := ((Y.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  have : IsScalarTower k Γ(Y,W) Γ(Y,U) := IsScalarTower.of_algebraMap_eq fun r => by
    have hh := (Y.baseRingToStructurePresheaf k).naturality_apply i.op r
    simp only [Functor.const_obj_obj, Functor.const_obj_map, ConcreteCategory.id_apply] at hh
    exact hh
  have hR : Function.Injective (algebraMap Γ(Y,W) Γ(Y,U)) :=
    AlgebraicGeometry.map_injective_of_isIntegral Y i
  have := hW.isLocalization_basicOpen g
  obtain ⟨m,n,A,C,ha,hc,hcross⟩ := exists_tensorCrossProducts_cleared_linearCombinations (k := k) g hR ρ hρ
    (fun j => lineChartValue E bE hE (q j)) (fun i => lineChartValue M bM hM (p i))
  refine ⟨g,hU,bE,bM,hE,hM,m,n,A,C,ha,hc,fun x => ?_⟩
  have hEq := externalAuxiliaryCompatibility_eq_zero_iff_tensorValues (k := k) F M E e p
    (fun i => ∑ j, x i j • q j) hU (RingHom.id _) Function.injective_id bE bM hE hM
  simp only [RingHom.id_apply, lineChartValue_baseSum] at hEq
  exact hEq.trans (hcross x)

end
end GonalityDensity

#print axioms GonalityDensity.exists_principalOpen_externalAuxiliaryCompatibility_cleared
#print axioms GonalityDensity.exists_tensorCrossProducts_cleared_linearCombinations
#print axioms GonalityDensity.exists_principalOpen_externalAuxiliaryCompatibility_uniform
