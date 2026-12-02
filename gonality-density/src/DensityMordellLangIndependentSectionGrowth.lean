import DensityMordellLangAmpleAffineGenerators
import DensityMordellLangCartierSections
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Independent products of sections from an affine ratio chart

Algebraically independent section ratios give independent monomials.
Padding each exponent block by the denominator makes all the monomials
global sections of one fixed tensor power.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u v

private theorem linearIndependent_box_monomials {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {d : ℕ} (a : Fin d → R) (ha : AlgebraicIndependent k a) (p : ℕ) :
    LinearIndependent k (fun s : Fin d → Fin (p + 1) => ∏ i, a i ^ (s i).val) := by
  let e (s : Fin d → Fin (p + 1)) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (s i).val)
  have he : Function.Injective e := by
    intro x y h
    funext i
    apply Fin.ext
    exact congrArg (fun v : Fin d →₀ ℕ => v i) h
  have hBasis := (MvPolynomial.basisMonomials (Fin d) k).linearIndependent.comp e he
  have hMap := hBasis.map' (MvPolynomial.aeval a).toLinearMap (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp ha))
  simpa [Function.comp_def, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial,
    Finsupp.prod_pow, e] using hMap

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : Type v} (t : I → Γ(L.obj, ⊤))

private def tensorWord : ∀ n : ℕ, (Fin n → I) → Γ(TauCeti.tensorPow L.obj n, ⊤)
  | 0, _ => (1 : Γ(X, (⊤ : X.Opens)))
  | n + 1, a => tmulRight L.obj (tensorWord n (fun i => a i.succ)) (t (a 0))

private theorem tensorWord_restrict {U : X.Opens} (s : Γ(L.obj, ⊤))
    (h : U ≤ L.obj.nonvanishingLocus s) (n : ℕ) (a : Fin n → I) :
    let j : U ⟶ ⊤ := homOfLE le_top
    (TauCeti.tensorPow L.obj n).presheaf.map j.op (tensorWord L t n a) =
      (∏ i, sectionRatio L s (t (a i)) h) •
        (TauCeti.tensorPow L.obj n).presheaf.map j.op (tensorPowSection s n) := by
  intro j
  induction n with
  | zero => simp [tensorWord, tensorPowSection_zero]
  | succ n ih =>
    rw [tensorWord, tensorPowSection_succ, map_tmulRight, ih, map_tmulRight, Fin.prod_univ_succ]
    let c := sectionRatio L s (t (a 0)) h
    have ha : L.obj.presheaf.map j.op (t (a 0)) = c • L.obj.presheaf.map j.op s :=
      (sectionRatio_smul L s (t (a 0)) h).symm
    rw [ha, tmulRight_smul, LinearMap.map_smul, smul_smul, mul_comm c]

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the ratios to one denominator are algebraically independent, rectangular
ranges of monomials give a quantitative lower bound for the actual section ranks. -/
theorem pow_succ_le_sectionFinrank_of_independent_ratios
    {k : Type u} [Field k] [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {d : ℕ} (hd : 0 < d) (s : Γ(L.obj, ⊤)) (a : Fin d → Γ(L.obj, ⊤))
    {U : X.Opens} (hU : U ≤ L.obj.nonvanishingLocus s) (p : ℕ) (hp : 0 < p)
    (hInd : letI : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
      AlgebraicIndependent k (fun i => sectionRatio L s (a i) hU)) :
    (p + 1) ^ d ≤ lineBundleSectionFinrank k (LineBundleClass.mk L ^ (d * p)) := by
  classical
  let j : U ⟶ ⊤ := homOfLE le_top
  letI : Algebra k Γ(X, U) := ((X.baseRingToStructurePresheaf k).app (op U)).hom.toAlgebra
  let n := d * p
  let M := TauCeti.tensorPow L n
  let E : TauCeti.tensorPow L.obj n ≅ M.obj := (eqToIso (InvertibleSheaf.tensorPow_obj L n)).symm
  let denom := linePowerSection L s n
  let τ : Option (Fin d) → Γ(L.obj, ⊤) := fun x => x.elim s a
  let e : Fin d × Fin p ≃ Fin n := finProdFinEquiv
  let word (m : Fin d → Fin (p + 1)) (z : Fin n) : Option (Fin d) :=
    let w := e.symm z
    if w.2.val < (m w.1).val then some w.1 else none
  let v (m : Fin d → Fin (p + 1)) : Γ(M.obj, ⊤) :=
    E.hom.app ⊤ (tensorWord L τ n (word m))
  have ha₀ (m : Fin d → Fin (p + 1)) :
      (∏ i, sectionRatio L s (τ (word m i)) (U := U) hU) =
        ∏ i, (sectionRatio L s (a i) (U := U) hU) ^ (m i).val := by
    rw [← Equiv.prod_comp e (fun i => sectionRatio L s (τ (word m i)) (U := U) hU)]
    simp only [word, Equiv.symm_apply_apply, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [apply_ite τ, Option.elim_some, Option.elim_none, apply_ite
      (fun x => sectionRatio L s x (U := U) hU), τ, sectionRatio_self]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    let c : Fin (p + 1) := m i
    have hc : c.val ≤ p := Nat.lt_succ_iff.mp c.isLt
    let w : Fin c.val ≃ {u : Fin p // u.val < c.val} :=
      ⟨fun u => ⟨⟨u.val, u.isLt.trans_le hc⟩, u.isLt⟩,
        fun u => ⟨u.val.val, u.property⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.card_coe]
    simpa using (Fintype.card_congr w).symm
  have hNorm (m : Fin d → Fin (p + 1)) :
      M.obj.presheaf.map j.op (v m) =
        (∏ i, (sectionRatio L s (a i) (U := U) hU) ^ (m i).val) •
          M.obj.presheaf.map j.op denom := by
    have h := congrArg (E.hom.app U) (tensorWord_restrict L τ s (U := U) hU n (word m))
    change E.hom.app U _ = E.hom.app U _ at h
    rw [Hom.app_smul, ha₀] at h
    have hNat (w : Γ(TauCeti.tensorPow L.obj n, ⊤)) :
        E.hom.app U ((TauCeti.tensorPow L.obj n).presheaf.map j.op w) =
          M.obj.presheaf.map j.op (E.hom.app ⊤ w) := by
      simpa only [Scheme.Modules.mapPresheaf_app, unop_op] using E.hom.mapPresheaf.naturality_apply j.op w
    rw [hNat, hNat] at h
    exact h
  letI : Module k Γ(M.obj, U) := Module.compHom _ (algebraMap k Γ(X, U))
  haveI : IsScalarTower k Γ(X, U) Γ(M.obj, U) := IsScalarTower.of_compHom k _ _
  let res : Γ(M.obj, ⊤) →ₗ[k] Γ(M.obj, U) :=
    { toFun := M.obj.presheaf.map j.op
      map_add' := map_add _
      map_smul' := by
        intro r y
        change M.obj.presheaf.map j.op ((baseRingToGlobalSections k X r) • y) =
          ((X.baseRingToStructurePresheaf k).app (op U) r) • M.obj.presheaf.map j.op y
        rw [Scheme.Modules.map_smul]
        rfl }
  let f : Γ(X, U) →ₗ[k] Γ(M.obj, U) :=
    (LinearMap.toSpanSingleton Γ(X, U) Γ(M.obj, U) (M.obj.presheaf.map j.op denom)).restrictScalars k
  have hF : Function.Injective f := by
    change Function.Injective fun r : Γ(X, U) => r • M.obj.presheaf.map j.op denom
    refine @Scheme.Modules.injective_smul_of_le_nonvanishingLocus X M.obj M.property U
      (M.obj.presheaf.map j.op denom) ?_
    rw [@Scheme.Modules.nonvanishingLocus_map X M.obj M.property ⊤ U j denom]
    have hd₀ : 0 < n := Nat.mul_pos hd hp
    rw [show @Scheme.Modules.nonvanishingLocus X M.obj M.property ⊤ denom =
      @Scheme.Modules.nonvanishingLocus X L.obj L.property ⊤ s from
      nonvanishingLocus_linePowerSection L s hd₀]
    exact le_inf le_rfl hU
  have hLI := (linearIndependent_box_monomials _ hInd p).map' f (LinearMap.ker_eq_bot.mpr hF)
  have hv : LinearIndependent k v := by
    apply LinearIndependent.of_comp res
    have hEq : (res ∘ v) = (f ∘ fun m : Fin d → Fin (p + 1) =>
        ∏ i, (sectionRatio L s (a i) (U := U) hU) ^ (m i).val) := funext hNorm
    rw [hEq]
    exact hLI
  let e₀ := cohomologyZeroBaseLinearEquiv k X M.obj
  have hvc := hv.map' e₀.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e₀.symm.injective)
  rw [← LineBundleClass.mk_tensorPow, lineBundleSectionFinrank_mk]
  change (p + 1) ^ d ≤ Module.finrank k (Cohomology M.obj 0)
  have hQC : M.obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj M
  have hFT : M.obj.IsFiniteType := InvertibleSheaf.isFiniteType_obj M
  have hFin : Module.Finite k (Cohomology M.obj 0) :=
    @Scheme.Modules.finite_cohomology_of_isProjectiveOver k _ _ X _ _ M.obj hQC hFT 0
  have hCard : Fintype.card (Fin d → Fin (p + 1)) ≤ Module.finrank k (Cohomology M.obj 0) :=
    @LinearIndependent.fintype_card_le_finrank k (Cohomology M.obj 0) _ _ _ _ hFin _ _ _ hvc
  simpa only [Fintype.card_fun, Fintype.card_fin] using hCard

end
end GonalityDensity

#print axioms GonalityDensity.pow_succ_le_sectionFinrank_of_independent_ratios
