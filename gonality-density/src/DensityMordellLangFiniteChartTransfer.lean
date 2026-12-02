import DensityMordellLangPolynomialDeformationTransfer
import DensityMordellLangPolynomialSpecialFibre

/-! # Specializing to one isolated closed intersection point -/

namespace GonalityDensity

open scoped Polynomial
open Polynomial

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Specialize an arbitrary generically finite system to a finite chart of
the special intersection where the equations are weakly regular. The chart
may collect several closed points and retain all of their multiplicities. -/
theorem chart_charpoly_dvd_first_deformation_coefficient
    {k : Type*} [Field k] {m : ℕ} (g : Fin m → MvPolynomial (Fin m) k[X]) (v : Fin m)
    [Module.Finite (FractionRing k[X]) (MvPolynomial (Fin m) (FractionRing k[X]) ⧸
      Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] (FractionRing k[X])) (g j))))]
    (L : Type*) [CommRing L] [Algebra k L] [Algebra (MvPolynomial (Fin m) k) L]
    [IsScalarTower k (MvPolynomial (Fin m) k) L] :
    let E := FractionRing k[X]
    let P := MvPolynomial (Fin m) k
    let f i := MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (g i)
    let I₀ := Ideal.span (Set.range f)
    let Q := I₀.map (algebraMap P L)
    let IE := Ideal.span (Set.range (fun j ↦ MvPolynomial.map (algebraMap k[X] E) (g j)))
    RingTheory.Sequence.IsWeaklyRegular L (List.ofFn (fun j ↦ algebraMap P L (f j))) →
    Function.Surjective (algebraMap P (L ⧸ Q)) →
    ∀ [Module.Finite k (L ⧸ Q)] (D : Polynomial (Polynomial k)), D ≠ 0 →
      (Algebra.lmul E (MvPolynomial (Fin m) E ⧸ IE)
        (Ideal.Quotient.mk IE (MvPolynomial.X v))).charpoly ∣
        deformationParameterMap (algebraMap k[X] E X) D →
      D.trailingCoeff ≠ 0 ∧ (Algebra.lmul k (L ⧸ Q)
        (Ideal.Quotient.mk Q (algebraMap P L (MvPolynomial.X v)))).charpoly ∣ D.trailingCoeff := by
  classical
  intro E P f I₀ Q IE hseq hgen₀ hFin D hD hdiv
  let : Algebra k[X] L[X] := (Polynomial.mapRingHom (algebraMap k L)).toAlgebra
  let : IsScalarTower k k[X] L[X] := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change C (algebraMap k L a) = (C a).map (algebraMap k L)
    rw [Polynomial.map_C]
  let ψ : MvPolynomial (Fin m) k[X] →ₐ[k[X]] L[X] :=
    MvPolynomial.aeval (fun i ↦ C (algebraMap P L (MvPolynomial.X i)))
  have hψX (i : Fin m) : ψ (MvPolynomial.X i) = C (algebraMap P L (MvPolynomial.X i)) :=
    MvPolynomial.aeval_X _ i
  have hψ (z : MvPolynomial (Fin m) k[X]) :
      (ψ z).eval 0 = algebraMap P L (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) z) := by
    let F := (Polynomial.evalRingHom (0 : L)).comp ψ.toRingHom
    let G := (algebraMap P L).comp (MvPolynomial.map (Polynomial.evalRingHom (0 : k)))
    have he : F = G := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change (ψ (MvPolynomial.C a)).eval 0 =
          algebraMap P L (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (MvPolynomial.C a))
        rw [MvPolynomial.aeval_C, MvPolynomial.map_C]
        change (a.map (algebraMap k L)).eval 0 = _
        rw [← map_zero (algebraMap k L), Polynomial.eval_map_apply]
        exact IsScalarTower.algebraMap_apply k P L _
      · intro i
        change (ψ (MvPolynomial.X i)).eval 0 = _
        rw [hψX, Polynomial.eval_C]
        change algebraMap P L (MvPolynomial.X i) =
          algebraMap P L (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (MvPolynomial.X i))
        exact congrArg (algebraMap P L) (MvPolynomial.map_X (Polynomial.evalRingHom (0 : k)) i).symm
    exact DFunLike.congr_fun he z
  let I := Ideal.span (Set.range g)
  let J := Ideal.span (Set.range fun i ↦ ψ (g i))
  let T := L[X] ⧸ J
  let : CommRing T := inferInstanceAs (CommRing (L[X] ⧸ J))
  let : Algebra k T := inferInstanceAs (Algebra k (L[X] ⧸ J))
  let : Algebra k[X] T := inferInstanceAs (Algebra k[X] (L[X] ⧸ J))
  let : IsScalarTower k k[X] T := inferInstanceAs (IsScalarTower k k[X] (L[X] ⧸ J))
  let J₀ := deformationFibreIdeal k T
  have hJ : J = Ideal.ofList (List.ofFn (fun i ↦ ψ (g i))) :=
    (Ideal.ofList_ofFn (fun i ↦ ψ (g i))).symm
  have hX : algebraMap k[X] T X = Ideal.Quotient.mk J X := by
    change Ideal.Quotient.mk J ((X : k[X]).map (algebraMap k L)) = _
    rw [Polynomial.map_X]
  have hreg : Function.Injective fun z : T ↦ (X : k[X]) • z := by
    have hspecial : ((List.ofFn (fun i ↦ ψ (g i))).map (Polynomial.evalRingHom (0 : L))) =
        List.ofFn (fun j ↦ algebraMap P L (f j)) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i ↦ hψ (g i))
    have hr := polynomial_deformation_parameter_regular (List.ofFn (fun i ↦ ψ (g i)))
      (hspecial.symm ▸ hseq)
    rw [← hJ] at hr
    intro a b hab
    apply hr
    simpa only [Algebra.smul_def, hX] using hab
  let π := (Polynomial.aeval (R := L) (0 : L)).restrictScalars k
  have hπ (z : L[X]) : π z = z.eval 0 := by
    change Polynomial.eval₂ (algebraMap L L) 0 z = _
    rw [Algebra.algebraMap_self, Polynomial.eval₂_id]
  have hsurj : Function.Surjective π := fun a ↦ ⟨C a, by rw [hπ, Polynomial.eval_C]⟩
  have hker : RingHom.ker π.toRingHom = Ideal.span {(X : L[X])} := by
    ext z
    rw [RingHom.mem_ker]
    change π z = 0 ↔ z ∈ Ideal.span {(X : L[X])}
    rw [hπ, ← coeff_zero_eq_eval_zero, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  have hreduce : J.map π = Q := by
    change (Ideal.span (Set.range fun i ↦ ψ (g i))).map _ =
      (Ideal.span (Set.range f)).map _
    rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext fun i ↦ (hπ _).trans (hψ (g i)))
  have hJ₀ : J₀ = Ideal.span {Ideal.Quotient.mk J X} := by
    change (Ideal.span {(X : k[X])}).map (algebraMap k[X] T) = _
    rw [Ideal.map_span, Set.image_singleton, hX]
  obtain ⟨e, he⟩ := quotient_specialFibre_equiv π hsurj X hker J
  let e' := ((Ideal.quotientEquivAlgOfEq k hJ₀).trans e).trans
    (Ideal.quotientEquivAlgOfEq k hreduce)
  have he' (z : L[X]) : e' (Ideal.Quotient.mk J₀ (Ideal.Quotient.mk J z)) =
      Ideal.Quotient.mk Q (π z) := by
    dsimp only [e']
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk, he,
      Ideal.quotientEquivAlgOfEq_mk]
  let : Module.Finite k (T ⧸ J₀) := Module.Finite.equiv e'.symm.toLinearEquiv
  let φ : (MvPolynomial (Fin m) k[X] ⧸ I) →ₐ[k[X]] T :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k[X] J).comp ψ) (by
      change I ≤ RingHom.ker ((Ideal.Quotient.mkₐ k[X] J).comp ψ).toRingHom
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)))
  have hφ (z : MvPolynomial (Fin m) k[X]) :
      φ (Ideal.Quotient.mk I z) = Ideal.Quotient.mk J (ψ z) := rfl
  have hcompat (z : MvPolynomial (Fin m) k[X]) :
      e' (Ideal.Quotient.mk J₀ (φ (Ideal.Quotient.mk I z))) =
        algebraMap P (L ⧸ Q) (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) z) := by
    rw [hφ, he', hπ, hψ]
    rfl
  have hgen : Function.Surjective (Ideal.Quotient.mk J₀ ∘ φ) := by
    intro y
    obtain ⟨a, ha⟩ := hgen₀ (e' y)
    obtain ⟨z, hz⟩ := MvPolynomial.map_surjective (σ := Fin m) (Polynomial.evalRingHom (0 : k))
      (fun c ↦ ⟨C c, Polynomial.eval_C⟩) a
    refine ⟨Ideal.Quotient.mk I z, e'.injective ?_⟩
    change e' (Ideal.Quotient.mk J₀ (φ (Ideal.Quotient.mk I z))) = e' y
    rw [hcompat, hz, ha]
  obtain ⟨hn, hs⟩ := whole_local_charpoly_dvd_first_deformation_coefficient_of_polynomial_cuts
    g v φ hgen hreg D hD hdiv
  refine ⟨hn, ?_⟩
  let y := Ideal.Quotient.mk J₀ (φ (Ideal.Quotient.mk I (MvPolynomial.X v)))
  have hy : e' y = Ideal.Quotient.mk Q (algebraMap P L (MvPolynomial.X v)) := by
    dsimp only [y]
    rw [hcompat, MvPolynomial.map_X]
    rfl
  have hc : e'.toLinearEquiv.conj (Algebra.lmul k (T ⧸ J₀) y) =
      Algebra.lmul k (L ⧸ Q) (e' y) := by
    ext w
    simp only [LinearEquiv.conj_apply_apply, AlgEquiv.toLinearEquiv_apply]
    change e' (y * e'.symm w) = e' y * w
    rw [map_mul, e'.apply_symm_apply]
  rw [← hy, ← hc, LinearEquiv.charpoly_conj]
  exact hs

end GonalityDensity

#print axioms GonalityDensity.chart_charpoly_dvd_first_deformation_coefficient
