import DensityCommonSliceAvoidance
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.Morphisms.Flat.NonZeroDivisors
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Regular sections of globally generated line bundles

On a projective scheme, avoiding the associated primes in a finite
affine trivializing cover gives a regular section. Embedded associated
primes matter in the applications to nonreduced hyperplane cuts.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem mono_unitHom_of_affine_regular {X : Scheme.{u}} (M : X.Modules)
    (s : Γ(M, ⊤)) {J : Type*} (U : J → X.affineOpens)
    (V : J → X.Opens) (b : ∀ j, (U j).val ⟶ V j)
    (t : ∀ j, SheafOfModules.free (R := X.ringCatSheaf.over (V j)) PUnit ≅ M.over (V j))
    (hCov : ∀ x : X, ∃ j, x ∈ (U j).val)
    (hr : ∀ j, IsSMulRegular Γ(X, (U j).val)
      (trivializationCoordinate M (t j) (b j) (M.presheaf.map (U j).val.leTop.op s))) :
    Mono (M.unitHomEquivTop.symm s : (𝟙_ X.Modules) ⟶ M) := by
  let f : (𝟙_ X.Modules) ⟶ M := M.unitHomEquivTop.symm s
  change Mono f
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro A
  let T := A.unop
  change Function.Injective (f.app T)
  intro a a' he
  apply X.IsSheaf.section_ext
  intro x hx
  obtain ⟨j, hj⟩ := hCov x
  let P := T ⊓ (U j).val
  let l : P ⟶ T := homOfLE inf_le_left
  let m : P ⟶ (U j).val := homOfLE inf_le_right
  refine ⟨P, l.le, ⟨hx, hj⟩, ?_⟩
  have hloc : f.app P (X.presheaf.map l.op a) =
      f.app P (X.presheaf.map l.op a') := by
    have ha := f.mapPresheaf.naturality_apply l.op a
    have ha' := f.mapPresheaf.naturality_apply l.op a'
    exact ha.trans ((congrArg (M.presheaf.map l.op) he).trans ha'.symm)
  let coord := trivializationCoordinate M (t j) (m ≫ b j)
  have hcoef : coord (M.presheaf.map P.leTop.op s) =
      X.presheaf.map m.op (trivializationCoordinate M (t j) (b j)
        (M.presheaf.map (U j).val.leTop.op s)) := by
    change trivializationCoordinate M (t j) (m ≫ b j) (M.presheaf.map P.leTop.op s) = _
    rw [← trivializationCoordinate_map M (t j) (b j) m]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
    rfl
  have hh := congrArg coord hloc
  change X.presheaf.map l.op a = X.presheaf.map l.op a'
  apply (U j).property.isSMulRegular_map m.le (hr j)
  have hloc_app (z : Γ(X, P)) : coord (f.app P z) = z * coord (M.presheaf.map P.leTop.op s) := by
    have h := congrArg coord (M.unitHomEquivTop_symm_val_app s P z)
    change coord (f.app P z) = coord (z • M.presheaf.map P.leTop.op s) at h
    rw [LinearEquiv.map_smul, smul_eq_mul] at h
    exact h
  rw [hloc_app, hloc_app, hcoef] at hh
  change _ • _ = _ • _
  exact (mul_comm _ _).trans (hh.trans (mul_comm _ _))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A globally generated line bundle over an infinite field on a
quasi-compact locally Noetherian scheme admits a regular section
which also generates the line bundle at a prescribed finite family of points. -/
theorem exists_regular_section_of_globallyGenerated_avoiding
    {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [CompactSpace X] [IsLocallyNoetherian X]
    (L : InvertibleSheaf X) (hL : L.IsGloballyGenerated) {I : Type*} [Finite I] (x₀ : I → X) :
    ∃ s : Γ(L.obj, ⊤), Mono (L.obj.unitHomEquivTop.symm s : (𝟙_ X.Modules) ⟶ L.obj) ∧
      ∀ i, x₀ i ∈ L.obj.nonvanishingLocus s := by
  classical
  let M := L.obj
  choose V t ht using fun x : X => exists_mem_trivialization M x
  choose W hW hxW hWV using fun x : X => exists_isAffineOpen_mem_and_subset (ht x)
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X))
    (fun x => (W x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  let U (j : J) : X.affineOpens := ⟨W j, hW j⟩
  let R (j : J) := Γ(X, (U j).val)
  have hRing (j : J) : IsNoetherianRing (R j) :=
    IsLocallyNoetherian.component_noetherian (U j)
  let D (j : J) := {p : Ideal (R j) // p ∈ associatedPrimes (R j) (R j)}
  have hFinite (j : J) : Finite (D j) := (associatedPrimes.finite (R j) (R j)).to_subtype
  let z (j : J) (p : D j) : X :=
    (U j).property.fromSpec ⟨p.val, p.property.isPrime⟩
  let q : (Σ j : J, D j) ⊕ I → X := Sum.elim (fun i => z i.1 i.2) x₀
  obtain ⟨s, hs⟩ := exists_section_nonvanishing_at_finite_points (K := k) L hL q
  let b (j : J) : (U j).val ⟶ V j := homOfLE (hWV j)
  let r (j : J) : R j := trivializationCoordinate M (t j) (b j)
    (M.presheaf.map (U j).val.leTop.op s)
  have hr (j : J) : IsSMulRegular (R j) (r j) := by
    intro a a' he
    have hreg : r j ∉ ⋃ p ∈ associatedPrimes (R j) (R j), (p : Set (R j)) := by
      intro h
      obtain ⟨p, hp, hmem⟩ := Set.mem_iUnion₂.mp h
      let p₀ : D j := ⟨p, hp⟩
      let p' : PrimeSpectrum (R j) := ⟨p, hp.isPrime⟩
      have hnv : z j p₀ ∈ L.obj.nonvanishingLocus s := hs (Sum.inl ⟨j, p₀⟩)
      have hzU : z j p₀ ∈ (U j).val := by
        have hz : z j p₀ ∈ (U j).property.fromSpec.opensRange := Set.mem_range_self p'
        exact (U j).property.opensRange_fromSpec ▸ hz
      have hB : z j p₀ ∈ X.basicOpen (r j) := by
        rw [show X.basicOpen (r j) = M.nonvanishingLocus
          (M.presheaf.map (U j).val.leTop.op s) from
          (nonvanishingLocus_eq_basicOpen (t j) (b j) _).symm, nonvanishingLocus_map]
        exact ⟨hzU, hnv⟩
      change p' ∈ (U j).property.fromSpec ⁻¹ᵁ X.basicOpen (r j) at hB
      rw [(U j).property.fromSpec_preimage_basicOpen] at hB
      exact hB hmem
    rw [biUnion_associatedPrimes_eq_zero_divisors] at hreg
    change r j • a = r j • a' at he
    have hsub : r j • (a - a') = 0 := by rw [smul_sub, he, sub_self]
    by_contra h
    exact hreg ⟨a - a', sub_ne_zero.mpr h, hsub⟩
  refine ⟨s, mono_unitHom_of_affine_regular M s U (fun j => V j) b (fun j => t j) ?_ hr,
    fun i => hs (Sum.inr i)⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ x))
  exact ⟨⟨y, hy⟩, hxy⟩

/-- A globally generated line bundle over an infinite field on a
quasi-compact locally Noetherian scheme admits a regular section. -/
theorem exists_mono_unit_of_globallyGenerated
    {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [CompactSpace X] [IsLocallyNoetherian X]
    (L : InvertibleSheaf X) (hL : L.IsGloballyGenerated) :
    ∃ f : (𝟙_ X.Modules) ⟶ L.obj, Mono f := by
  obtain ⟨s, hf, -⟩ := exists_regular_section_of_globallyGenerated_avoiding (k := k)
    L hL (fun i : Empty => i.elim)
  exact ⟨L.obj.unitHomEquivTop.symm s, hf⟩

/-- A globally generated line bundle on a quasi-compact locally Noetherian
scheme over an infinite field is the class of a Cartier divisor. -/
theorem exists_cartierIdeal_of_globallyGenerated
    {k : Type u} [Field k] [Infinite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [CompactSpace X] [IsLocallyNoetherian X]
    (L : InvertibleSheaf X) (hL : L.IsGloballyGenerated) :
    ∃ (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      LineBundleClass.mk hI.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
  obtain ⟨s, hs⟩ := exists_mono_unit_of_globallyGenerated (k := k) L hL
  let O := InvertibleSheaf.trivial X
  let f : O.obj ⟶ L.obj := (InvertibleSheaf.trivialObjIsoUnit X).hom ≫ s
  have hF : Mono f := inferInstanceAs (Mono ((InvertibleSheaf.trivialObjIsoUnit X).hom ≫ s))
  let M := O.tensorProduct L.dual
  let φ : M.obj ⟶ 𝟙_ X.Modules := InvertibleSheaf.twistedToUnit O L f
  have hφ : Mono φ := (InvertibleSheaf.mono_twistedToUnit_iff O L f).mpr hF
  refine ⟨φ.imageIdealSheaf, M.isEffectiveCartier_imageIdealSheaf φ, ?_⟩
  rw [M.mk_toInvertibleSheaf_imageIdealSheaf φ, LineBundleClass.mk_tensorProduct,
    LineBundleClass.mk_trivial, one_mul, ← LineBundleClass.inv_mk]

end
end GonalityDensity

#print axioms GonalityDensity.exists_mono_unit_of_globallyGenerated
#print axioms GonalityDensity.exists_regular_section_of_globallyGenerated_avoiding
#print axioms GonalityDensity.exists_cartierIdeal_of_globallyGenerated
