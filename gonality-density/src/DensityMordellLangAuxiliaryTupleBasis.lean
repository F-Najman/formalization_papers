import DensityMordellLangNormalizedAuxiliaryHeight

open Finset CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

namespace GonalityDensity

/-- Embedding each element of a spanning family in each tuple coordinate
spans the entire space of tuples. -/
theorem span_tupleSingle_eq_top {k I A V : Type*} [Field k]
    [Fintype I] [DecidableEq I] [AddCommGroup V] [Module k V]
    (v : A → V) (hv : Submodule.span k (Set.range v) = ⊤) :
    Submodule.span k (Set.range (fun x : I × A => (Pi.single x.1 (v x.2) : I → V))) = ⊤ := by
  let W := Submodule.span k (Set.range (fun x : I × A => (Pi.single x.1 (v x.2) : I → V)))
  have h (i : I) (a : V) : (Pi.single i a : I → V) ∈ W := by
    have hh : Submodule.span k (Set.range v) ≤ W.comap (LinearMap.single k (fun _ : I => V) i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨(i,j),rfl⟩
    exact hh (hv.symm ▸ (Submodule.mem_top : a ∈ (⊤ : Submodule k V)))
  refine top_unique fun w _ => ?_
  have hw : w = ∑ i, (Pi.single i (w i) : I → V) := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j (fun i hi => Pi.single_eq_of_ne hi.symm _),
      Pi.single_eq_same]
  rw [hw]
  exact W.sum_mem fun i _ => h i _

/-- The arithmetic column order on pairs gives the coefficient vector
of each component of the numerator tuple. -/
theorem sum_smul_tupleSingle_apply {k I A V : Type*} [Field k]
    [Fintype I] [Fintype A] [DecidableEq I] [AddCommGroup V] [Module k V]
    (v : A → V) (c : I × A → k) (i : I) :
    (∑ x : I × A, c x • (Pi.single x.1 (v x.2) : I → V)) i = ∑ a, c (i,a) • v a := by
  rw [Finset.sum_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro a _
    simp [Pi.smul_apply]
  · intro j hj
    simp [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hj)]


set_option backward.isDefEq.respectTransparency false in
/-- Surjective reindexing has no effect on the compatibility of the
actual numerator and frame tuples. -/
theorem externalAuxiliaryCompatibility_reindex_eq_zero_iff
    {k I J : Type*} [Field k] {Y : Scheme} [Y.Over (Spec (CommRingCat.of k))]
    (F M E : InvertibleSheaf Y) (e : F.obj ⊗ M.obj ≅ E.obj)
    (p : I → Γ(M.obj, ⊤)) (q : I → Γ(E.obj, ⊤)) (f : J → I) (hf : Function.Surjective f) :
    externalAuxiliaryCompatibility (k := k) F M E e (p ∘ f) (q ∘ f) = 0 ↔
      externalAuxiliaryCompatibility (k := k) F M E e p q = 0 := by
  constructor
  · intro h
    funext xy
    obtain ⟨x,hx⟩ := hf xy.1
    obtain ⟨y,hy⟩ := hf xy.2
    have hh := congrFun h (x,y)
    change externalAuxiliaryCompatibility (k := k) F M E e p q (f x,f y) = 0 at hh
    change externalAuxiliaryCompatibility (k := k) F M E e p q xy = 0
    simpa only [hx,hy,Prod.mk.eta] using hh
  · intro h
    funext xy
    exact congrFun h (f xy.1, f xy.2)

end GonalityDensity

#print axioms GonalityDensity.span_tupleSingle_eq_top
#print axioms GonalityDensity.sum_smul_tupleSingle_apply

#print axioms GonalityDensity.externalAuxiliaryCompatibility_reindex_eq_zero_iff
