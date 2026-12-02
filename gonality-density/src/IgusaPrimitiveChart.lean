import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Eisenstein
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.Ideal.Colon

/-!
# Eisenstein charts for primitive Igusa generators

The local coordinate on the level-`r + 1` formal group lies in the iterated Verschiebung
kernel. Its primitive equation is obtained by dividing the iterated kernel equation by the
equation for the kernel of the last `r` Verschiebungs. The residue orders of the
Verschiebung series and the simple zero of the first linear coefficient give an Eisenstein
equation for this primitive chart over the completed base DVR.
-/

open IsLocalRing Polynomial
open scoped PowerSeries

namespace IgusaPrimitiveChart

noncomputable section

section Equations

variable {A : Type*} [CommRing A]

/-- Divide a power series with zero constant coefficient by the coordinate. -/
def divideCoordinate (f : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f

private theorem coordinate_mul_divideCoordinate {f : A⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) : PowerSeries.X * divideCoordinate f = f := by
  ext (_ | n)
  · simpa only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
      zero_mul] using hf.symm
  · rw [PowerSeries.coeff_succ_X_mul, divideCoordinate, PowerSeries.coeff_mk]

/-- The Verschiebung series taking the level-`r + 1` coordinate to the level-one coordinate.
Here `V i` takes the level-`i + 1` coordinate to the level-`i` coordinate. -/
def tail (V : ℕ → A⟦X⟧) : ℕ → A⟦X⟧
  | 0 => PowerSeries.X
  | r + 1 => (tail V r).subst (V (r + 1))

/-- The residual equation cutting out primitive level-`r + 1` elements. -/
def primitive (V : ℕ → A⟦X⟧) (r : ℕ) : A⟦X⟧ :=
  (divideCoordinate (V 0)).subst (tail V r)

variable (V : ℕ → A⟦X⟧) (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)

include hV in
@[simp] theorem constantCoeff_tail (r : ℕ) : PowerSeries.constantCoeff (tail V r) = 0 := by
  induction r with
  | zero => exact PowerSeries.constantCoeff_X
  | succ r ih =>
    rw [tail, PowerSeries.constantCoeff_subst_of_constantCoeff_zero' (hV (r + 1)),
      Algebra.algebraMap_self_apply, ih]

include hV in
theorem constantCoeff_primitive (r : ℕ) :
    PowerSeries.constantCoeff (primitive V r) = PowerSeries.coeff 1 (V 0) := by
  rw [primitive, PowerSeries.constantCoeff_subst_of_constantCoeff_zero'
    (constantCoeff_tail V hV r), Algebra.algebraMap_self_apply, divideCoordinate,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add]

include hV in
/-- The entire level kernel equation is the product of the tail and primitive equations. -/
theorem kernel_eq_tail_mul_primitive (r : ℕ) :
    (V 0).subst (tail V r) = tail V r * primitive V r := by
  have ht := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_tail V hV r)
  calc
    _ = (PowerSeries.X * divideCoordinate (V 0)).subst (tail V r) := by
      rw [coordinate_mul_divideCoordinate (hV 0)]
    _ = tail V r * primitive V r := by
      rw [PowerSeries.subst_mul ht, PowerSeries.subst_X (R := A) ht, primitive]

private theorem map_subst_zero_constant {B : Type*} [CommRing B]
    (φ : A →+* B) (f : A⟦X⟧) {g : A⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.map φ) (f.subst g) =
      ((PowerSeries.map φ) f).subst ((PowerSeries.map φ) g) :=
  PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg) f

variable [IsLocalRing A]

include hV in
theorem residue_order_tail (p : ℕ) (hres : ∀ i,
    ((V i).map (residue A)).order = (p : ℕ∞)) (r : ℕ) :
    ((tail V r).map (residue A)).order = ((p ^ r : ℕ) : ℕ∞) := by
  induction r with
  | zero => simp [tail, PowerSeries.order_X]
  | succ r ih =>
    rw [tail, map_subst_zero_constant (residue A) _ (hV (r + 1)),
      PowerSeries.order_subst (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hV, map_zero]),
      hres, ih, pow_succ, Nat.cast_mul, mul_comm]

include hV in
/-- In a supersingular residue fibre, the primitive equation has order equal to the Igusa
degree `(p - 1) * p ^ r`. -/
theorem residue_order_primitive (p : ℕ) (hp : 0 < p) (hres : ∀ i,
    ((V i).map (residue A)).order = (p : ℕ∞)) (r : ℕ) :
    ((primitive V r).map (residue A)).order = (((p - 1) * p ^ r : ℕ) : ℕ∞) := by
  have hdiv : ((divideCoordinate (V 0)).map (residue A)).order = ((p - 1 : ℕ) : ℕ∞) := by
    have h := hres 0
    rw [← coordinate_mul_divideCoordinate (hV 0), map_mul, PowerSeries.map_X,
      PowerSeries.order_mul, PowerSeries.order_X] at h
    apply (ENat.add_right_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤))
    change 1 + ((divideCoordinate (V 0)).map (residue A)).order = 1 + ((p - 1 : ℕ) : ℕ∞)
    rw [h, add_comm]
    exact_mod_cast (Nat.sub_add_cancel hp).symm
  rw [primitive, map_subst_zero_constant (residue A) _ (constantCoeff_tail V hV r),
    PowerSeries.order_subst (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_tail V hV r, map_zero]), residue_order_tail V hV p hres r, hdiv,
    Nat.cast_mul, mul_comm]

include hV in
/-- The colon of the full kernel ideal by the tail kernel ideal is the primitive ideal. -/
theorem kernel_colon_eq_primitive [IsDomain A] (p : ℕ) (hres : ∀ i,
    ((V i).map (residue A)).order = (p : ℕ∞)) (r : ℕ) :
    (Ideal.span {(V 0).subst (tail V r)} : Ideal A⟦X⟧).colon
        (Ideal.span {tail V r}) = Ideal.span {primitive V r} := by
  have ht : tail V r ≠ 0 := by
    intro ht
    have hord := residue_order_tail V hV p hres r
    rw [ht, map_zero, PowerSeries.order_zero] at hord
    exact ENat.natCast_ne_top _ hord.symm
  have hreg : IsLeftRegular (tail V r) := fun _ _ h ↦ mul_left_cancel₀ ht h
  rw [kernel_eq_tail_mul_primitive V hV, Ideal.colon_span]
  exact Ideal.span_mul_colon_singleton hreg _

end Equations

section CompleteDVR

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [IsAdicComplete (maximalIdeal A) A]

/-- Weierstrass preparation of a power series with a uniformizer as constant coefficient
gives a monic Eisenstein polynomial. -/
theorem exists_eisenstein_factorization {g : A⟦X⟧} {d : ℕ}
    (horder : (g.map (residue A)).order = (d : ℕ∞))
    (hconst : Irreducible (PowerSeries.constantCoeff g)) :
    ∃ (f : A[X]) (u : A⟦X⟧), g.IsWeierstrassFactorization f u ∧
      f.IsEisensteinAt (maximalIdeal A) ∧ f.natDegree = d := by
  have hg : g.map (residue A) ≠ 0 := by
    intro hzero
    rw [hzero, PowerSeries.order_zero] at horder
    exact ENat.natCast_ne_top d horder.symm
  obtain ⟨f, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  have hdeg : f.natDegree = d := by rw [H.natDegree_eq_toNat_order_map, horder, ENat.toNat_natCast]
  have hconst_eq : PowerSeries.constantCoeff g = f.coeff 0 * PowerSeries.constantCoeff u := by
    rw [H.eq_mul, map_mul]
    rfl
  refine ⟨f, u, H, H.isDistinguishedAt.monic.isEisensteinAt_of_mem_of_notMem
    (maximalIdeal.isMaximal A).ne_top H.isDistinguishedAt.mem ?_, hdeg⟩
  intro hf
  have hmem : PowerSeries.constantCoeff g ∈ maximalIdeal A ^ 2 := by
    rw [hconst_eq, mul_comm]
    exact (maximalIdeal A ^ 2).mul_mem_left _ hf
  rw [TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal,
    IsDiscreteValuationRing.addVal_uniformizer hconst] at hmem
  norm_num at hmem

/-- The coordinate ring cut out by a distinguished formal equation. -/
abbrev ChartRing (g : A⟦X⟧) := A⟦X⟧ ⧸ Ideal.span {g}

/-- The coordinate in the formal chart. -/
def coordinate (g : A⟦X⟧) : ChartRing g :=
  Ideal.Quotient.mk _ PowerSeries.X

/-- A formal equation cutting out a finite free, totally ramified DVR whose uniformizer
is the image of the chosen coordinate. The ramification index is the full rank over the
base and the relative residue degree is one. -/
structure Chart (g : A⟦X⟧) (d : ℕ) : Prop where
  domain : IsDomain (ChartRing g)
  dvr : IsDiscreteValuationRing (ChartRing g)
  finite : Module.Finite A (ChartRing g)
  free : Module.Free A (ChartRing g)
  uniformizer : Irreducible (coordinate g)
  generated : Algebra.adjoin A {coordinate g} = ⊤
  rank_eq : Module.finrank A (ChartRing g) = d
  ramification : ∀ (q : Ideal (ChartRing g)), q.IsMaximal →
    q.ramificationIdx A = d ∧ q.inertiaDeg A = 1

/-- The quotient by a formal series with finite positive residue order and a uniformizer
as constant coefficient is a totally ramified DVR of that degree. -/
theorem chart_of_residue_order {g : A⟦X⟧} {d : ℕ} (hd : 0 < d)
    (horder : (g.map (residue A)).order = (d : ℕ∞))
    (hconst : Irreducible (PowerSeries.constantCoeff g)) : Chart g d := by
  obtain ⟨f, u, H, he, hdeg⟩ := exists_eisenstein_factorization horder hconst
  have hm := H.isDistinguishedAt.monic
  have hpos : 0 < f.natDegree := hdeg ▸ hd
  have hprime : Prime f := (he.irreducible (maximalIdeal.isMaximal A).isPrime
    hm.isPrimitive hpos).prime
  let e : AdjoinRoot f ≃ₐ[A] ChartRing g := H.algEquivQuotient
  have : IsDomain (AdjoinRoot f) := AdjoinRoot.isDomain_of_prime hprime
  have : IsDomain (ChartRing g) := e.symm.toMulEquiv.isDomain _
  let basis := (AdjoinRoot.powerBasis' hm).basis.map e.toLinearEquiv
  have : FaithfulSMul A (AdjoinRoot f) :=
    AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hm (natDegree_pos_iff_degree_pos.mp hpos)
  have : FaithfulSMul A (ChartRing g) :=
    (faithfulSMul_iff_algebraMap_injective A (ChartRing g)).2 <| by
      intro x y hxy
      apply FaithfulSMul.algebraMap_injective A (AdjoinRoot f)
      apply e.injective
      simpa only [e.commutes] using hxy
  have hcoord : e (AdjoinRoot.root f) = coordinate g := by
    change H.algEquivQuotient (Ideal.Quotient.mk _ (X : A[X])) = _
    rw [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply]
    change (Ideal.quotientEquivAlgOfEq A _) (Ideal.Quotient.mk _ ((X : A[X]) : A⟦X⟧)) = _
    rw [Ideal.quotientEquivAlgOfEq_mk, Polynomial.coe_X]
    rfl
  have hroot : aeval (coordinate g) f = 0 := by
    rw [← hcoord, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hadj : Algebra.adjoin A {coordinate g} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    intro b
    obtain ⟨c, rfl⟩ := e.surjective b
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective c
    exact ⟨P, by rw [← hcoord, aeval_algHom_apply, AdjoinRoot.aeval_eq]⟩
  refine ⟨inferInstance, he.isDiscreteValuationRing_of_adjoin_eq_top hroot hadj,
    Module.Finite.of_basis basis, Module.Free.of_basis basis,
    he.irreducible_of_adjoin_eq_top hroot hadj, hadj, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis basis, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hdeg]
  · intro q hq
    exact ⟨(he.ramificationIdx_eq_natDegree hroot hadj q).trans hdeg,
      he.inertiaDeg_eq_one hroot hadj q⟩

/-- The formal primitive generator equation defines a totally ramified DVR of degree
`(p - 1) * p ^ r` whenever the reduced Verschiebung series have order `p` and the linear
coefficient of the first Verschiebung is a uniformizer. -/
theorem primitive_chart (V : ℕ → A⟦X⟧) (hV : ∀ i, PowerSeries.constantCoeff (V i) = 0)
    (p : ℕ) (hp : 1 < p) (hres : ∀ i, ((V i).map (residue A)).order = (p : ℕ∞))
    (hHasse : Irreducible (PowerSeries.coeff 1 (V 0))) (r : ℕ) :
    Chart (primitive V r) ((p - 1) * p ^ r) := by
  apply chart_of_residue_order
  · exact Nat.mul_pos (Nat.sub_pos_of_lt hp) (pow_pos (by omega) r)
  · exact residue_order_primitive V hV p (by omega) hres r
  · rw [constantCoeff_primitive V hV]
    exact hHasse

end CompleteDVR
end
end IgusaPrimitiveChart
