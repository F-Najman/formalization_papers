import DensityMordellLangResidueCoordinates

/-! # Codimensions of contractions to blocks of coordinates -/

namespace GonalityDensity

open MvPolynomial

/-- Contract a polynomial prime to the subring in the selected variables. -/
noncomputable def coordinateContraction {k σ : Type*} [Field k]
    (p : Ideal (MvPolynomial σ k)) (U : Set σ) : Ideal (MvPolynomial U k) :=
  p.comap (MvPolynomial.rename (R := k) (Subtype.val : U → σ)).toRingHom

instance {k σ : Type*} [Field k] (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (U : Set σ) :
    (coordinateContraction p U).IsPrime :=
  Ideal.IsPrime.comap _

/-- A transcendence flag computes the height of each coordinate contraction:
count exactly the complementary coordinates retained in the selected block
union. -/
theorem height_coordinateContraction_eq_natCard
    {k σ : Type*} [Field k] [Finite σ]
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (B U : Set σ)
    (hInd : AlgebraicIndepOn k (residueCoordinates p) B)
    (hAlg : ∀ i ∈ U, IsAlgebraic
      (Algebra.adjoin k (residueCoordinates p '' (B ∩ U))) (residueCoordinates p i)) :
    (coordinateContraction p U).height = (Nat.card {i : U // (i : σ) ∉ B} : ℕ∞) := by
  let q := coordinateContraction p U
  let f := MvPolynomial.rename (R := k) (Subtype.val : U → σ)
  let a := residueCoordinates p
  let b := residueCoordinates q
  let B' : Set U := Subtype.val ⁻¹' B
  have hf : q = p.comap f.toRingHom := rfl
  let e := Ideal.ResidueField.mapₐ q p f hf
  have he (x : U) : e (b x) = a x := by
    change Ideal.ResidueField.map q p f.toRingHom hf
      (algebraMap (MvPolynomial U k) q.ResidueField (X x)) = _
    rw [Ideal.ResidueField.map_algebraMap]
    change algebraMap (MvPolynomial σ k) p.ResidueField (MvPolynomial.rename Subtype.val (X x)) = _
    rw [MvPolynomial.rename_X]
    rfl
  let inclusion : B' → B := fun x ↦ ⟨x.1.1, x.2⟩
  have hInj : Function.Injective inclusion := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : B ↦ (z : σ)) h))
  have hInd' : AlgebraicIndepOn k b B' := by
    apply AlgebraicIndependent.of_comp e
    convert hInd.comp inclusion hInj using 1
    ext x
    exact he x.1
  have hSet : e '' (b '' B') = a '' (B ∩ U) := by
    ext x
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, ⟨hj, j.2⟩, (he j).symm⟩
    · rintro ⟨i, ⟨hB, hU⟩, rfl⟩
      exact ⟨b ⟨i, hU⟩, ⟨⟨i, hU⟩, hB, rfl⟩, he ⟨i, hU⟩⟩
  let L := Algebra.adjoin k (b '' B')
  let eL := L.equivMapOfInjective e e.injective
  have hLC : L.map e = Algebra.adjoin k (a '' (B ∩ U)) := by
    change (Algebra.adjoin k (b '' B')).map e = _
    rw [AlgHom.map_adjoin, hSet]
  have hAlg' (i : U) : IsAlgebraic L (b i) := by
    have h : IsAlgebraic (L.map e) (e (b i)) := by rw [hLC, he]; exact hAlg i i.2
    have hc : RingHom.comp (algebraMap (L.map e) p.ResidueField) eL.toRingEquiv =
        RingHom.comp e (algebraMap L q.ResidueField) := by
      apply RingHom.ext
      intro x
      rfl
    exact h.of_ringHom_of_comp_eq eL.toRingEquiv e eL.surjective e.injective hc
  exact height_eq_natCard_compl_of_residueCoordinates q B' hInd' hAlg'

end GonalityDensity

#print axioms GonalityDensity.height_coordinateContraction_eq_natCard
