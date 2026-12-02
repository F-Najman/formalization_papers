import DensityMordellLangCartierDegreeWitness
import DensitySliceCartierCut

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Set

namespace GonalityDensity
universe u
noncomputable section

variable {k : Type u} [Field k] [Infinite k]
local notation "S" => Spec (CommRingCat.of k)
local notation "P[" n "]" => Proj (homogeneousSubmodule k (Fin ((n : ℕ) + 1) → k))

omit [Infinite k] in
/-- Proper schemes of dimension at most zero over a field are finite, including
nonreduced schemes. -/
theorem isFinite_of_proper_of_topologicalKrullDim_le_zero {Z : Scheme.{u}}
    (f : Z ⟶ S) [IsProper f] (hDim : topologicalKrullDim Z ≤ 0) : IsFinite f := by
  have : IsNoetherian Z := isNoetherian_of_finiteType f
  have hD (D : irreducibleComponents Z) : (D.val : Set Z).Finite := by
    have : IrreducibleSpace D.val := Subtype.irreducibleSpace D.property.1
    have : Nonempty (IrreducibleCloseds D.val) :=
      ⟨⟨univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    have hd : topologicalKrullDim D.val = 0 := le_antisymm
      ((topologicalKrullDim_subspace_le Z D.val).trans hDim) Order.krullDim_nonneg
    have : Subsingleton D.val := topologicalKrullDim_eq_zero_iff_subsingleton.mp hd
    exact Set.toFinite _
  have : Finite (irreducibleComponents Z) :=
    (NoetherianSpace.finite_irreducibleComponents (α := Z)).to_subtype
  have hUnion : (Set.univ : Set Z) = ⋃ D : irreducibleComponents Z, D.val := by
    ext x
    exact ⟨fun _ => mem_iUnion.mpr ⟨⟨irreducibleComponent x,
      irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩,
      fun _ => mem_univ _⟩
  have hFin : (Set.univ : Set Z).Finite := hUnion ▸ Set.finite_iUnion hD
  have : Finite Z := Set.finite_univ_iff.mp hFin
  have : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton f fun _ => Set.toFinite _
  exact IsFinite.of_locallyQuasiFinite f

set_option backward.isDefEq.respectTransparency false in
/-- On an integral projectively embedded curve the bounded Euler degree
is realized by a Cartier section over the field of definition. -/
theorem curve_cartierCutChain_of_eulerDegreeBound {N cap : ℕ}
    (X : Over S) [IsIntegral X.left]
    (j : X.left ⟶ P[N]) [IsClosedImmersion j]
    (hj : j ≫ projToSpec k (Fin (N + 1) → k) = X.hom)
    (hDim : topologicalKrullDim X.left ≤ 1)
    (L : InvertibleSheaf X.left) (hL : L.IsGloballyGenerated)
    (hdeg : letI : X.left.Over S := ⟨X.hom⟩
      eulerAt (k := k) (N := N) (LineBundleClass.mk L) -
        eulerAt (k := k) (N := N) (1 : LineBundleClass X.left) ≤ (cap : ℤ)) :
    CartierCutChainDegreeBound 1 X (LineBundleClass.mk L) cap := by
  let : X.left.Over S := ⟨X.hom⟩
  have : j.IsOver S := by
    constructor
    rw [over_eq_projToSpec]
    exact hj
  have hProper : IsProper X.hom := hj ▸ inferInstanceAs (IsProper (j ≫ projToSpec k _))
  have : IsNoetherian X.left := isNoetherian_of_finiteType X.hom
  obtain ⟨s, hs⟩ := exists_section_nonvanishing_at_finite_points (K := k) L hL
    (fun _ : Unit => genericPoint X.left)
  have hs₀ : s ≠ 0 := by
    intro he
    simpa [he, L.obj.nonvanishingLocus_zero] using hs ()
  obtain ⟨I, hI, hClass, _⟩ := exists_effectiveCartier_avoiding_nonvanishingLocus L s hs₀
  refine ⟨I, hI, by rw [hClass, inv_inv], ?_⟩
  let f := I.subschemeι ≫ X.hom
  have hDimI : topologicalKrullDim I.subscheme ≤ 0 := by
    have hlt : topologicalKrullDim I.subscheme < topologicalKrullDim X.left := by
      rw [← topologicalKrullDim_range_of_isPreimmersion I.subschemeι, I.range_subschemeι]
      have ht := I.support.isClosed.isOpen_compl.topologicalKrullDim_compl_lt
        hI.dense_support_compl (ne_top_of_le_ne_top
          (fun h => ENat.natCast_ne_top 1 (WithBot.coe_inj.mp h)) hDim)
      have hcc : (((I.support : Set X.left)ᶜ)ᶜ) = (I.support : Set X.left) := by
        ext x
        simp
      rwa [hcc] at ht
    exact ENat.WithBot.lt_add_one_iff (m := 0).mp (by simpa using hlt.trans_le hDim)
  have : IsProper f := inferInstanceAs (IsProper (I.subschemeι ≫ X.hom))
  have hFin : IsFinite f := isFinite_of_proper_of_topologicalKrullDim_le_zero f hDimI
  refine ⟨hFin, ?_⟩
  let : I.subscheme.Over S := ⟨f⟩
  have : IsFinite (I.subscheme ↘ S) := hFin
  have hh := lineBundleEulerDifference_of_cartier j I hI (LineBundleClass.mk L)
  rw [hClass, mul_inv_cancel] at hh
  change _ = eulerAt (k := k) (N := N) (LineBundleClass.pullback I.subschemeι (LineBundleClass.mk L)) at hh
  rw [eulerAt_eq_finrank_of_isFinite_over_field] at hh
  exact_mod_cast hh ▸ hdeg

end
end GonalityDensity

#print axioms GonalityDensity.isFinite_of_proper_of_topologicalKrullDim_le_zero
#print axioms GonalityDensity.curve_cartierCutChain_of_eulerDegreeBound
