import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree

/-!
# Selecting a horizontal component in a varying divisor family

Effective divisors of bounded degree supported on a fixed finite set form
a finite set. A closed projection containing the supports of an infinite
family therefore has a component which dominates the curve.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

noncomputable section

universe u

/-- Only finitely many effective Weil divisors of weighted degree at most `d`
can be supported on a fixed finite set with positive weights. -/
theorem finite_effectiveDivisors_supported_of_degree_le {P : Type*} (w : P → ℤ)
    (hw : ∀ x, 0 < w x) {A : Set P} (hA : A.Finite) (d : ℕ) :
    {D : WeilDivisor P | 0 ≤ D ∧ WeilDivisor.weightedDegree w D ≤ d ∧
      (D.support : Set P) ⊆ A}.Finite := by
  classical
  let B := {D : WeilDivisor P | 0 ≤ D ∧ WeilDivisor.weightedDegree w D ≤ d ∧
    (D.support : Set P) ⊆ A}
  have hcoeff (D : B) (x : P) : WeilDivisor.coeff D.val x ≤ (d : ℤ) := by
    by_cases hx : x ∈ D.val.support
    · apply le_trans _ D.property.2.1
      rw [WeilDivisor.weightedDegree_apply, Finsupp.sum]
      have hOne : 1 ≤ w x := hw x
      have hprod : WeilDivisor.coeff D.val x ≤ WeilDivisor.coeff D.val x * w x :=
        le_mul_of_one_le_right (WeilDivisor.coeff_nonneg D.property.1 x) hOne
      refine hprod.trans ?_
      exact Finset.single_le_sum
        (fun y _ ↦ mul_nonneg (WeilDivisor.coeff_nonneg D.property.1 y) (hw y).le) hx
    · have hz := Finsupp.notMem_support_iff.mp hx
      change D.val x ≤ (d : ℤ)
      rw [hz]
      exact Int.natCast_nonneg d
  let _ : Finite A := hA.to_subtype
  let code (D : B) (x : A) : Fin (d + 1) :=
    ⟨(WeilDivisor.coeff D.val x.val).toNat, by have := hcoeff D x.val; omega⟩
  have hinj : Function.Injective code := by
    intro D E h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ A
    · have hval := congrArg Fin.val (congrFun h ⟨x, hx⟩)
      change (WeilDivisor.coeff D.val x).toNat = (WeilDivisor.coeff E.val x).toNat at hval
      have := WeilDivisor.coeff_nonneg D.property.1 x
      have := WeilDivisor.coeff_nonneg E.property.1 x
      omega
    · exact (Finsupp.notMem_support_iff.mp (fun hD ↦ hx (D.property.2.2 hD))).trans
        (Finsupp.notMem_support_iff.mp (fun hE ↦ hx (E.property.2.2 hE))).symm
  have : Finite B := Finite.of_injective code hinj
  exact Set.toFinite _

/-- An infinite image of a closed projection to a proper curve must come from
at least one component that maps onto the whole curve. -/
theorem exists_component_surjects_of_infinite_range
    {k : Type u} [Field k] {T C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [NoetherianSpace T] (p : T ⟶ C) (hp : IsClosedMap p) (h : (Set.range p).Infinite) :
    ∃ Z ∈ irreducibleComponents T, p '' Z = Set.univ := by
  have : IsNoetherian C := Scheme.IsCurveOver.isNoetherian k C
  by_contra! hbad
  have hdim := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k).le
  have hfin (Z : Set T) (hZ : Z ∈ irreducibleComponents T) : (p '' Z).Finite := by
    have hc := hp Z (isClosed_of_mem_irreducibleComponents Z hZ)
    refine Scheme.finite_of_isClosed_of_genericPoint_notMem hdim hc ?_
    intro hg
    exact hbad Z hZ (Set.eq_univ_of_forall fun x ↦ (genericPoint_specializes x).mem_closed hc hg)
  apply h
  refine (NoetherianSpace.finite_irreducibleComponents.biUnion hfin).subset ?_
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ ⋃₀ irreducibleComponents T := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
  exact Set.mem_iUnion₂.mpr ⟨Z, hZ, x, hxZ, rfl⟩

/-- If infinitely many effective divisor fibres of bounded degree have their
supports in the image of the closed projection from the total divisor, some
irreducible component of the total divisor is horizontal over the curve. -/
theorem exists_horizontal_component_of_divisor_fibres
    {k : Type u} [Field k] {T C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [NoetherianSpace T] (p : T ⟶ C) [IsProper p]
    {ι : Type*} (E : ι → SchemeWeilDivisor C) (d : ℕ)
    (hE : (Set.range E).Infinite) (heff : ∀ i, 0 ≤ E i)
    (hdeg : ∀ i, SchemeWeilDivisor.relativeDegree (C ↘ Spec (.of k)) (E i) ≤ d)
    (hsupp : ∀ i (x : CodimensionOnePoint C), x ∈ (E i).support → x.val ∈ Set.range p) :
    ∃ Z ∈ irreducibleComponents T, p '' Z = Set.univ := by
  apply exists_component_surjects_of_infinite_range (k := k) p p.isClosedMap
  intro hfin
  let A : Set (CodimensionOnePoint C) := Subtype.val ⁻¹' Set.range p
  have hA : A.Finite := hfin.preimage Subtype.val_injective.injOn
  let w (x : CodimensionOnePoint C) := ((C ↘ Spec (.of k)).residueDegree x : ℤ)
  have hw (x : CodimensionOnePoint C) : 0 < w x := by
    apply Int.natCast_pos.mpr
    exact Nat.pos_of_ne_zero (Scheme.Hom.residueDegree_ne_zero_of_isClosed _
      (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        (Scheme.IsCurveOver.coheight_le_one (k := k)) x.property))
  apply hE ((finite_effectiveDivisors_supported_of_degree_le w hw hA d).subset ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨heff i, hdeg i, hsupp i⟩

#print axioms finite_effectiveDivisors_supported_of_degree_le
#print axioms exists_horizontal_component_of_divisor_fibres

end

end GonalityDensity
