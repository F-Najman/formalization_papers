import DensityMordellLangGraphFibreEliminant
import DensityMordellLangDominatingGenericComponents
import DensityMordellLangSelectedSeparatorHomogenization

open scoped TensorProduct

namespace GonalityDensity

open MvPolynomial

set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1800000

/-- A component dominating a graph normalization gives a closed point of
the actual generic graph fibre. Its contractions retain exactly the
membership of the original component. -/
theorem exists_graph_generic_component
    {k σ ι : Type*} [Field k] {r : ℕ}
    (F : ι → MvPolynomial σ k) (l : Fin r → MvPolynomial σ k)
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime]
    (hp : Ideal.span (Set.range F) ≤ p)
    (hi : Function.Injective ((Ideal.Quotient.mkₐ k p).comp (MvPolynomial.aeval l)))
    : let R := MvPolynomial (Fin r) k
      let K := FractionRing R
      let I := Ideal.span (Set.range (fun j ↦ parameterFibreEquation (K := K) (projectionGraphCuts F l j)))
      let C := MvPolynomial σ K ⧸ I
      ∀ [Module.Finite K C], ∃ q : MaximalSpectrum C,
        ∀ P : MvPolynomial σ k,
          Ideal.Quotient.mk I (MvPolynomial.map (algebraMap k K) P) ∈ q.asIdeal ↔ P ∈ p := by
  classical
  intro R K I C _
  let J := Ideal.span (Set.range F)
  let A := MvPolynomial σ k ⧸ J
  let y (j : Fin r) := Ideal.Quotient.mk J (l j)
  letI : Algebra R A := (MvPolynomial.aeval (R := k) y).toRingHom.toAlgebra
  obtain ⟨e,he⟩ := exists_projectionGraph_tensorEquiv F l
  let B := MvPolynomial σ k ⧸ p
  let L := FractionRing B
  let a : A →+* L := (algebraMap B L).comp (Ideal.Quotient.factor hp)
  let j : R →+* L := a.comp (algebraMap R A)
  have hjEq : j = (algebraMap B L).comp (((Ideal.Quotient.mkₐ k p).comp (MvPolynomial.aeval l)).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change a (MvPolynomial.aeval (R := k) y (MvPolynomial.C c)) =
        algebraMap B L (Ideal.Quotient.mk p (MvPolynomial.aeval l (MvPolynomial.C c)))
      simp only [MvPolynomial.aeval_C]
      rfl
    · intro i
      change a (MvPolynomial.aeval (R := k) y (X i)) =
        algebraMap B L (Ideal.Quotient.mk p (MvPolynomial.aeval l (X i)))
      simp only [MvPolynomial.aeval_X]
      rfl
  have hj : Function.Injective j := by
    rw [hjEq]
    exact (IsFractionRing.injective B L).comp hi
  letI : Algebra R L := j.toAlgebra
  let g : K →+* L := IsFractionRing.lift hj
  letI : Algebra K L := g.toAlgebra
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := L) (fun t ↦ by
      change j t = g (algebraMap R K t)
      exact (IsFractionRing.lift_algebraMap (K := K) hj t).symm)
  let a' : A →ₐ[R] L := ⟨a,fun _ ↦ rfl⟩
  let h : K ⊗[R] A →ₐ[K] L := Algebra.TensorProduct.lift
    (Algebra.ofId K L) a' (fun _ _ ↦ Commute.all _ _)
  let f : C →+* L := h.toRingHom.comp e.symm.toRingEquiv.toRingHom
  let q := RingHom.ker f
  have hq : q.IsPrime := RingHom.ker_isPrime _
  have : IsArtinianRing C := IsArtinianRing.of_finite K C
  have hqmax : q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q
  refine ⟨⟨q,hqmax⟩,fun P ↦ ?_⟩
  have hP : f (Ideal.Quotient.mk I (MvPolynomial.map (algebraMap k K) P)) =
      algebraMap B L (Ideal.Quotient.mk p P) := by
    rw [← he P]
    change h (e.symm (e (1 ⊗ₜ[R] Ideal.Quotient.mk J P))) = _
    rw [e.symm_apply_apply]
    dsimp [h]
    rw [map_one,one_mul]
    rfl
  change f (Ideal.Quotient.mk I (MvPolynomial.map (algebraMap k K) P)) = 0 ↔ P ∈ p
  rw [hP,map_eq_zero_iff _ (IsFractionRing.injective B L),Ideal.Quotient.eq_zero_iff_mem]

end GonalityDensity

#print axioms GonalityDensity.exists_graph_generic_component
