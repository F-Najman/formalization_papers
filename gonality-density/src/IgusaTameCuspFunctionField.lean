import IgusaTameCuspJValue
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # The function-field embedding of a punctured Tate branch -/

open AlgebraicGeometry CategoryTheory IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaFullLevelUniversal IgusaTameCuspInertia
open IgusaMarkedTower IgusaAuxiliaryOrdinary IgusaModularDegree
open scoped LaurentSeries PowerSeries WithZero

namespace IgusaTameCusp

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section FieldValued

universe u

variable {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (a : Spec (.of L) ⟶ X)
    (ha : a ≫ (X ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K L)))

include ha in
omit [IsIntegral X] in
private theorem appTop_mem_range_of_closed
    (hx : IsClosed ({a (closedPoint L)} : Set X)) (s : Γ(X, ⊤)) :
    (Scheme.ΓSpecIso (.of L)).hom (a.appTop s) ∈ Set.range (algebraMap K L) := by
  let x := a (closedPoint L)
  let f := X ↘ Spec (.of K)
  let e := residueFieldIsoBase f x hx
  let ψ := X.descResidueField (Scheme.stalkClosedPointTo a)
  have hψ : Spec.map ψ ≫ X.fromSpecResidueField x = a :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X a
  have hc : e.inv ≫ ψ = CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, SpecMap_residueFieldIsoBase_inv, ← Category.assoc, hψ]
    exact ha
  have hc' : ψ = e.hom ≫ CommRingCat.ofHom (algebraMap K L) := by
    rw [← hc, Iso.hom_inv_id_assoc]
  let w := (X.fromSpecResidueField x).appTop s
  refine ⟨e.hom ((Scheme.ΓSpecIso (X.residueField x)).hom w), ?_⟩
  have H := congrArg (fun (t : Γ(Spec (X.residueField x), ⊤) ⟶ CommRingCat.of L) => t w)
    (Scheme.ΓSpecIso_naturality ψ)
  rw [← hψ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  change algebraMap K L (e.hom ((Scheme.ΓSpecIso (X.residueField x)).hom w)) =
    (Scheme.ΓSpecIso (.of L)).hom ((Spec.map ψ).appTop w)
  rw [show (Scheme.ΓSpecIso (.of L)).hom ((Spec.map ψ).appTop w) =
    ψ ((Scheme.ΓSpecIso (X.residueField x)).hom w) from H, hc', CommRingCat.comp_apply]
  rfl

include ha in
/-- A field-valued point with a nonconstant section value is generic on a curve and extends
to an embedding of the function field compatible with the values of all global sections. -/
theorem exists_generic_pullback (hdim : topologicalKrullDim X ≤ 1) {s : Γ(X, ⊤)}
    (hnc : (Scheme.ΓSpecIso (.of L)).hom (a.appTop s) ∉ Set.range (algebraMap K L)) :
    ∃ φ : X.functionField →ₐ[K] L,
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X) = a ∧
      ∀ t : Γ(X, ⊤), φ (X.germToFunctionField ⊤ t) =
        (Scheme.ΓSpecIso (.of L)).hom (a.appTop t) := by
  have hx : a (closedPoint L) = genericPoint X := by
    by_contra hn
    exact hnc (appTop_mem_range_of_closed a ha (TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint hdim hn) s)
  obtain ⟨⟨x, ⟨φ, hφ⟩⟩, rfl⟩ := (SpecToEquivOfLocalRing X (.of L)).symm.surjective a
  change (Spec.map φ ≫ X.fromSpecStalk x) (closedPoint L) = genericPoint X at hx
  rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint] at hx
  subst x
  have hc : CommRingCat.ofHom (algebraMap K X.functionField) ≫ φ =
      CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← X.fromSpecStalk_genericPoint_comp_over (k := K), ← Category.assoc]
    exact ha
  let φ' : X.functionField →ₐ[K] L :=
    ⟨φ.hom, fun c => congrArg (fun h : CommRingCat.of K ⟶ CommRingCat.of L => h c) hc⟩
  refine ⟨φ', rfl, fun t => ?_⟩
  change φ (X.germToFunctionField ⊤ t) = (Scheme.ΓSpecIso (.of L)).hom
    ((Spec.map φ ≫ X.fromSpecStalk (genericPoint X)).appTop t)
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hnat (q : Γ(Spec X.functionField, ⊤)) :
      (Scheme.ΓSpecIso (.of L)).hom ((Spec.map φ).appTop q) =
      φ ((Scheme.ΓSpecIso X.functionField).hom q) :=
    congrArg (fun (h : Γ(Spec X.functionField, ⊤) ⟶ CommRingCat.of L) => h q)
      (Scheme.ΓSpecIso_naturality φ)
  rw [hnat, Scheme.fromSpecStalk_appTop]
  simp only [CommRingCat.comp_apply,
    show (homOfLE le_top : (⊤ : (Spec X.functionField).Opens) ⟶ ⊤) = 𝟙 _ from
      Subsingleton.elim _ _, op_id]
  let R := X.presheaf.stalk (genericPoint X)
  have H := (Spec R).presheaf.map_id (Opposite.op (⊤ : (Spec R).Opens))
  rw [H, CommRingCat.id_apply]
  change φ (X.germToFunctionField ⊤ t) =
    φ ((Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv (X.germToFunctionField ⊤ t)))
  rw [Iso.inv_hom_id_apply]

end FieldValued

section Tate

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (T : Mark K p N)

private abbrev F := K⸨X⸩
private abbrev L := CuspLevel K N

local instance : Field (L (K := K) (N := N)) :=
  TauCeti.LaurentSeries.Level.instField K ⟨N, NeZero.pos N⟩
local instance : Algebra (F (K := K)) (L (K := K) (N := N)) :=
  TauCeti.LaurentSeries.Level.instAlgebraLaurentSeries K ⟨N, NeZero.pos N⟩
local instance : Algebra K (L (K := K) (N := N)) :=
  TauCeti.LaurentSeries.Level.instAlgebra K ⟨N, NeZero.pos N⟩

omit [IsAlgClosed K] in
private theorem levelValuation_const_le (c : K) :
    levelValuation K N (algebraMap K (L (K := K) (N := N)) c) ≤ 1 := by
  have hc : (Valued.v : Valuation (F (K := K)) ℤᵐ⁰) (algebraMap K (F (K := K)) c) ≤ 1 := by
    rw [← WithZero.exp_zero, show (0 : ℤ) = -0 by simp, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    have hne : (0 : ℤ) ≠ n := by omega
    simp only [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact HahnSeries.coeff_single_of_ne hne.symm
  have H := TauCeti.LaurentSeries.Level.valuation_algebraMap K ⟨N, NeZero.pos N⟩
    (algebraMap K (F (K := K)) c)
  change levelValuation K N (algebraMap K (L (K := K) (N := N)) c) = _ at H
  rw [H]
  exact pow_le_one₀ zero_le hc

omit [IsAlgClosed K] in
private theorem levelValuation_const (c : K) (hc : c ≠ 0) :
    levelValuation K N (algebraMap K (L (K := K) (N := N)) c) = 1 := by
  apply le_antisymm (levelValuation_const_le c)
  have H := levelValuation_const_le (N := N) (c⁻¹)
  rw [map_inv₀, map_inv₀] at H
  apply (inv_le_one₀ (a := levelValuation K N (algebraMap K (L (K := K) (N := N)) c)) ?_).mp H
  exact lt_of_le_of_ne zero_le ((levelValuation K N).ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K (L (K := K) (N := N)))).mpr hc)).symm

variable {T}
variable (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)
variable (hc : cuspMarkPoint K N ζ hζ T.tame ∈ connectedComponent T.point)

private def branchToComponent : Spec (.of (L (K := K) (N := N))) ⟶ T.base :=
  IsOpenImmersion.lift T.inclusion (classifying ζ hζ T.tame) (by
    rintro y ⟨x, rfl⟩
    have hx : x = closedPoint (L (K := K) (N := N)) := Subsingleton.elim _ _
    rw [hx]
    change cuspMarkPoint K N ζ hζ T.tame ∈ Set.range (componentOpen K N T.tame T.fine T.point).ι
    rw [Scheme.Opens.range_ι, componentOpen_coe]
    exact hc)

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem branchToComponent_comp :
    branchToComponent ζ hζ hc ≫ T.inclusion = classifying ζ hζ T.tame :=
  IsOpenImmersion.lift_fac _ _ _

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem branchToComponent_over :
    branchToComponent ζ hζ hc ≫ T.baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap K (L (K := K) (N := N)))) := by
  change branchToComponent ζ hζ hc ≫ T.inclusion ≫ _ = _
  rw [← Category.assoc, branchToComponent_comp, classifying, classifyFullLevel_comp_structure T.tame T.fine]
  change extBase ≫ cuspBase K = _
  rw [extBase, cuspBase, ← Spec.map_comp]
  rfl

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem branchToComponent_j :
    (Scheme.ΓSpecIso (.of (L (K := K) (N := N)))).hom
      ((branchToComponent ζ hζ hc).appTop (markedFamily T).curve.j) =
        ((cuspEquation K).baseChange (L (K := K) (N := N))).j := by
  let U := universalFamily K N T.tame T.fine
  change (Scheme.ΓSpecIso (.of (L (K := K) (N := N)))).hom
    ((branchToComponent ζ hζ hc).appTop (U.curve.baseChange T.inclusion).j) = _
  rw [EllipticCurveGeom.j_baseChange]
  let s : Γ(fullLevelScheme K N, ⊤) := U.curve.j
  change (Scheme.ΓSpecIso (.of (L (K := K) (N := N)))).hom
    ((branchToComponent ζ hζ hc).appTop (T.inclusion.appTop s)) = _
  rw [← CommRingCat.comp_apply T.inclusion.appTop (branchToComponent ζ hζ hc).appTop,
    ← Scheme.Hom.comp_appTop, branchToComponent_comp]
  exact classifying_appTop_j ζ hζ T.tame T.fine

omit [Fact p.Prime] [CharP K p]

include hc in
/-- The actual Tate branch on a selected component induces a function-field embedding whose
j-value is that of the Tate equation. -/
theorem exists_tate_branch_embedding :
    ∃ φ : T.base.functionField →ₐ[K] (L (K := K) (N := N)),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ T.base.fromSpecStalk (genericPoint T.base) ≫
        T.inclusion = classifying ζ hζ T.tame ∧
      φ (tameJ T) = ((cuspEquation K).baseChange (L (K := K) (N := N))).j := by
  let : SmoothOfRelativeDimension 1 T.baseMap := component_smooth K N T.tame T.fine T.point
  have hdim' : topologicalKrullDim T.base ≤ 1 := by
    exact le_of_eq (topologicalKrullDim_eq_of_smoothOfRelativeDimension T.baseMap)
  let : LocallyOfFiniteType (T.base ↘ Spec (.of K)) :=
    (component_finiteType_quasiSeparated K N T.tame T.fine T.point).1
  have hn : (Scheme.ΓSpecIso (.of (L (K := K) (N := N)))).hom
      ((branchToComponent ζ hζ hc).appTop (markedFamily T).curve.j) ∉ Set.range (algebraMap K _) := by
    rw [branchToComponent_j]
    rintro ⟨a, ha⟩
    have hval := levelValuation_const_le (N := N) a
    have hp : 0 ≤ (levelValuation K N).ord (algebraMap K (L (K := K) (N := N)) a) :=
      (Valuation.mem_valuationSubring_iff_ord_nonneg _).mp hval
    rw [ha, ord_tate_j] at hp
    have hne := NeZero.pos N
    omega
  obtain ⟨φ, hφ, hvalue⟩ := exists_generic_pullback (branchToComponent ζ hζ hc)
    (branchToComponent_over ζ hζ hc) hdim' hn
  refine ⟨φ, ?_, ?_⟩
  · rw [← Category.assoc, hφ, branchToComponent_comp]
  · exact (hvalue (markedFamily T).curve.j).trans (branchToComponent_j ζ hζ hc)


include hc in
/-- The order on the Laurent level restricts to a positive integral multiple of the
normalized place of the selected component. In particular the normalized order of
its j-pole divides the level. -/
theorem exists_tate_branch_place :
    ∃ (φ : T.base.functionField →ₐ[K] (L (K := K) (N := N)))
      (P : Place K T.base.functionField) (e : ℕ),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ T.base.fromSpecStalk (genericPoint T.base) ≫
        T.inclusion = classifying ζ hζ T.tame ∧
      0 < e ∧ (∀ x, (levelValuation K N).ord (φ x) = (e : ℤ) * P.ord x) ∧
      P.ord (tameJ T) < 0 ∧ (-P.ord (tameJ T)).toNat ∣ N := by
  obtain ⟨φ, hφ, hJ⟩ := exists_tate_branch_embedding ζ hζ hc
  let v : Valuation T.base.functionField ℤᵐ⁰ := (levelValuation K N).comap φ.toRingHom
  have hJ' : v.ord (tameJ T) = -(N : ℤ) := by
    change (levelValuation K N).ord (φ (tameJ T)) = _
    rw [hJ, ord_tate_j]
  let e := v.ordIndex
  have he : 0 < e := by
    apply v.ordIndex_pos (f := tameJ T)
    rw [hJ']
    have hN := NeZero.pos N
    omega
  let : v.IsTrivialOn K := ⟨fun a ha => by
    change levelValuation K N (φ (algebraMap K T.base.functionField a)) = 1
    rw [φ.commutes]
    exact levelValuation_const a ha⟩
  let P : Place K T.base.functionField :=
    { valuation := v.normalization
      valuation_surjective := v.normalization_surjective he.ne'
      isTrivialOn := Valuation.IsTrivialOn.normalization v }
  have hord (x : T.base.functionField) : (levelValuation K N).ord (φ x) = (e : ℤ) * P.ord x := by
    have H := v.ord_normalization_mul_ordIndex x
    change P.ord x * (e : ℤ) = (levelValuation K N).ord (φ x) at H
    rw [mul_comm] at H
    exact H.symm
  have hmul := hord (tameJ T)
  rw [hJ, ord_tate_j] at hmul
  have hn : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hneg : P.ord (tameJ T) < 0 := by
    apply lt_of_not_ge
    intro h
    linarith [mul_nonneg he'.le h]
  refine ⟨φ, P, e, hφ, he, hord, hneg, e, ?_⟩
  have H : (N : ℤ) = (-P.ord (tameJ T)).toNat * (e : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -P.ord (tameJ T))]
    linarith only [hmul]
  exact_mod_cast H

end Tate

#print axioms exists_generic_pullback
#print axioms exists_tate_branch_embedding
#print axioms exists_tate_branch_place

end

end IgusaTameCusp
