import DensityMordellLangFiniteChartTransfer
import DensityMordellLangTensorCutChart

/-! # Specializing a deformation on the inverse image of a local intersection -/

namespace GonalityDensity

open TensorProduct Algebra.TensorProduct Polynomial MvPolynomial
open scoped TensorProduct Polynomial

variable {k R L ι : Type*} [Field k] [CommRing R] [CommRing L]
  [Algebra k R] [Algebra R L] [Algebra k L] [IsScalarTower k R L] [Fintype ι] {m : ℕ}

local notation "T" => MvPolynomial (Fin m) k
local notation "Kgen" => FractionRing (Polynomial k)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- If the special equations of a generic deformation are obtained by a
finite free coordinate cover, its generic eliminant specializes to a multiple
of the characteristic polynomial on the entire inverse image of the chosen
finite intersection chart. The other special components are unrestricted. -/
theorem finite_cover_chart_charpoly_dvd_initial
    [Algebra R T] [IsScalarTower k R T]
    (b : Module.Basis ι R T) (f : Fin m → R)
    (g : Fin m → MvPolynomial (Fin m) k[X]) (v : Fin m)
    (hg : ∀ i, MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i) = algebraMap R T (f i))
    [Module.Finite Kgen (MvPolynomial (Fin m) Kgen ⧸ Ideal.span
      (Set.range fun j ↦ MvPolynomial.map (algebraMap k[X] Kgen) (g j)))] :
    let I := Ideal.span (Set.range f)
    let J := I.map (algebraMap R L)
    let A := L ⧸ J
    let V := A ⊗[R] T
    let IE := Ideal.span (Set.range fun j ↦ MvPolynomial.map (algebraMap k[X] Kgen) (g j))
    RingTheory.Sequence.IsWeaklyRegular L (List.ofFn fun i ↦ algebraMap R L (f i)) →
    Function.Surjective (algebraMap R A) →
    ∀ [Module.Finite k A] (D : Polynomial (Polynomial k)), D ≠ 0 →
      (Algebra.lmul Kgen (MvPolynomial (Fin m) Kgen ⧸ IE)
        (Ideal.Quotient.mk IE (MvPolynomial.X v))).charpoly ∣
        deformationParameterMap (algebraMap k[X] Kgen Polynomial.X) D →
      ∃ hV : Module.Finite k V, letI := hV
        (Algebra.lmul k V ((1 : A) ⊗ₜ[R] (MvPolynomial.X v))).charpoly ∣ D.trailingCoeff := by
  classical
  intro I J A V IE hreg hsurj hfin D hD hdiv
  let U := L ⊗[R] T
  let : Algebra T U := Algebra.TensorProduct.rightAlgebra
  have hr (x : R) : algebraMap T U (algebraMap R T x) = algebraMap L U (algebraMap R L x) :=
    ((includeRight (R := R) (A := L) (B := T)).commutes x).trans (IsScalarTower.algebraMap_apply R L U x)
  let : IsScalarTower k T U := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k R T]
    exact (IsScalarTower.algebraMap_apply k L U x).trans (by
      rw [IsScalarTower.algebraMap_apply k R L]; exact (hr _).symm)
  let f₀ := fun i ↦ MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i)
  let I₀ := Ideal.span (Set.range f₀)
  let Q := I₀.map (algebraMap T U)
  let J' := J.map (algebraMap L U)
  have heq : I₀ = I.map (algebraMap R T) := by
    change Ideal.span (Set.range f₀) = (Ideal.span (Set.range f)).map _
    rw [Ideal.map_span, ← Set.range_comp]
    exact congrArg Ideal.span (congrArg Set.range (funext hg))
  have hQ : Q = J' := by
    change I₀.map (algebraMap T U) = _
    rw [heq]
    exact tensor_chart_cut_ideal I
  let e := (Algebra.TensorProduct.quotientTensorEquiv (R := R) L T L J).trans
    (Ideal.quotientEquivAlgOfEq L hQ.symm)
  have hV : Module.Finite k V := by
    let := Module.Finite.of_basis (b.baseChange A)
    exact Module.Finite.trans A V
  have hU : Module.Finite k (U ⧸ Q) := Module.Finite.equiv (e.toLinearEquiv.restrictScalars k)
  have heval (j : Fin m) : algebraMap T U (f₀ j) = algebraMap L U (algebraMap R L (f j)) := by
    exact (congrArg (algebraMap T U) (hg j)).trans (hr _)
  have hweak : RingTheory.Sequence.IsWeaklyRegular U (List.ofFn (fun j ↦ algebraMap T U (f₀ j))) := by
    have hh := tensor_chart_weakly_regular b _ hreg
    rw [List.map_ofFn] at hh
    rw [show (fun j ↦ algebraMap T U (f₀ j)) =
        ((algebraMap L U) ∘ fun j ↦ algebraMap R L (f j)) from funext heval]
    exact hh
  have hsp : Function.Surjective ((Ideal.Quotient.mk Q).comp (algebraMap T U)) := by
    intro z
    obtain ⟨y,hy⟩ := e.surjective z
    obtain ⟨x,hx⟩ := Algebra.TensorProduct.includeRight_surjective T hsurj y
    refine ⟨x, ?_⟩
    exact (congrArg e hx).trans hy
  obtain ⟨_,hc⟩ := chart_charpoly_dvd_first_deformation_coefficient g v U hweak hsp D hD hdiv
  let z : V := (1 : A) ⊗ₜ[R] (MvPolynomial.X v)
  have hz : e z = Ideal.Quotient.mk Q (algebraMap T U (MvPolynomial.X v)) := rfl
  let E := e.toLinearEquiv.restrictScalars k
  have he : E.conj (Algebra.lmul k V z) = Algebra.lmul k (U ⧸ Q) (e z) := by
    ext x
    change e (z * e.symm x) = e z * x
    rw [map_mul, e.apply_symm_apply]
  refine ⟨hV, ?_⟩
  rw [← E.charpoly_conj, he,hz]
  exact hc

end GonalityDensity

#print axioms GonalityDensity.finite_cover_chart_charpoly_dvd_initial
