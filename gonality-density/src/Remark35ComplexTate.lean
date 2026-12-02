import Theorem12SquareCongruenceCover
import X1191.PrimeMarkedTateGenerators
import X1191.TateReconstruction
import X1191.ComplexPointDensity
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Fricke

/-! The two Tate generators on the fine complex modular open.

The proof follows the rational construction in X1191.PrimeModuliTate. Here the coefficient
algebra and the polynomial relations are taken over ℂ.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open TauCeti.AlgebraicGeometry.UniversalTate WeierstrassCurve WeierstrassCurve.UniversalTate
open NajmanSupersingular.YOneModel UpperHalfPlane TauCeti.AlgebraicGeometry
open X1191

namespace Remark35ComplexTate
noncomputable section

variable (N : ℕ) [NeZero N] [Fact (4 ≤ N)]

abbrev Y := Spec (.of ℂ) ⨯ universalY.{0} N
instance : (Y N).Over (Spec (.of ℂ)) := ⟨prod.fst⟩

private abbrev hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

private abbrev i := openToModularJLineFiber N ℂ (hN N)

private local instance : IsIntegral (geometricCurve N ℂ) := by
  let : GeometricallyIntegral (TheoremTwelve.gammaOneComplexStructure N) :=
    TheoremTwelve.gammaOneComplex_geometricallyIntegral N Fact.out
  have : IsIntegral (modularJLineFiber N ℂ (hN N)) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (TheoremTwelve.gammaOneComplexStructure N)
  have : IsOpenImmersion (i N) := openToModularJLineFiber_isOpenImmersion N Fact.out ℂ (hN N)
  have : Nonempty (geometricCurve N ℂ) :=
    ⟨yOneComplexAnalyticPoint N Fact.out UpperHalfPlane.I⟩
  exact AlgebraicGeometry.isIntegral_of_isOpenImmersion (i N)

instance : IsIntegral (Y N) := IsIntegral.of_isIso (productIso N (Spec (.of ℂ))).hom

abbrev K := (Y N).functionField

private def complexPoint (τ : ℍ) : Spec (.of ℂ) ⟶ Y N :=
  prod.lift (𝟙 _) (gamma1QuotientEquivYOnePoints N Fact.out ⟦τ⟧)

private theorem smooth_curve : SmoothOfRelativeDimension 1 (Y N ↘ Spec (.of ℂ)) := by
  let S := Spec (.of ℂ)
  have hf : SmoothOfRelativeDimension 1 (structureMap N ℂ) :=
    EllObj.smoothOfRelativeDimension_one_yOne_structureMap S N
      (fun x ↦ (Spec.natCast_residueField_ne_zero_iff x).mpr (hN N)) (Fact.out : 4 ≤ N)
  let e := productIso N S
  change SmoothOfRelativeDimension 1 (prod.fst : Y N ⟶ S)
  rw [← show e.inv ≫ structureMap N ℂ = prod.fst from by
    rw [← productIso_hom_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (e.inv ≫ structureMap N ℂ))

/-- The fine complex modular open has a function field of transcendence degree one. -/
theorem isFunctionField : IsFunctionField ℂ (K N) := by
  have := smooth_curve N
  have := SmoothOfRelativeDimension.smooth 1 (Y N ↘ Spec (.of ℂ))
  apply (isFunctionField_functionField_iff ℂ).mpr
  exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension (Y N ↘ Spec (.of ℂ))

private theorem denseRange_uniformizedPoint :
    DenseRange (fun τ ↦ complexPoint N τ (IsLocalRing.closedPoint ℂ)) := by
  let S := Spec (.of ℂ)
  have := smooth_curve N
  have := SmoothOfRelativeDimension.smooth 1 (Y N ↘ S)
  apply Dense.mono _ (X1191.ComplexPointDensity.denseRange_geometric_points
    (C := ℂ) ((Y N) ↘ S))
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨z, hz⟩ := (gamma1QuotientEquivYOnePoints N Fact.out).surjective (p ≫ prod.snd)
  obtain ⟨τ, rfl⟩ := Quotient.exists_rep z
  refine ⟨τ, ?_⟩
  suffices hh : complexPoint N τ = p by
    exact congrArg (fun q : Spec (.of ℂ) ⟶ Y N ↦ q (IsLocalRing.closedPoint ℂ)) hh
  unfold complexPoint
  rw [hz]
  apply prod.hom_ext <;> simp
  change 𝟙 S = p ≫ ((Y N) ↘ S)
  simpa using hp.symm

private abbrev generic : Spec (.of (K N)) ⟶ (Y N) := (Y N).fromSpecStalk (genericPoint (Y N))

/-- The universal coefficient-ring map at the generic point of the complex moduli curve. -/
private def coordinates := Spec.preimage (generic N ≫ prod.snd ≫ yOneι N)

private def a : (K N) := coordinates N curveULift.a₁
private def b : (K N) := coordinates N curveULift.a₃

/-- Maps out of the function field agree if they agree on the two Tate parameters. -/
private theorem hom_ext {L : Type} [Field L] [Algebra ℂ L] (f g : K N →ₐ[ℂ] L)
    (ha : f (a N) = g (a N)) (hb : f (b N) = g (b N)) :
    f = g := by
  apply AlgHom.toRingHom_injective
  change (CommRingCat.ofHom f.toRingHom).hom = (CommRingCat.ofHom g.toRingHom).hom
  rw [← CommRingCat.hom_ext_iff]
  apply Spec.map_injective
  rw [← cancel_mono (generic N)]
  apply prod.hom_ext
  · apply Spec.preimage_injective
    apply CommRingCat.hom_ext
    have h' (φ : K N →ₐ[ℂ] L) :
        (Spec.preimage (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ generic N ≫ prod.fst)).hom =
          algebraMap ℂ L := by
      have hc : generic N ≫ prod.fst = Spec.map (CommRingCat.ofHom (algebraMap ℂ (K N))) :=
        Scheme.fromSpecStalk_comp_over (k := ℂ) (X := Y N) (genericPoint (Y N))
      rw [hc, ← Spec.map_comp, Spec.preimage_map]
      exact φ.comp_algebraMap
    exact (h' f).trans (h' g).symm
  · rw [← cancel_mono (yOneι N)]
    have h := ringHom_ext_uLift (f := f.toRingHom.comp (coordinates N).hom) (g := g.toRingHom.comp (coordinates N).hom) ha hb
    simp only [Category.assoc]
    rw [← Spec.map_preimage (generic N ≫ prod.snd ≫ yOneι N), ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext h)

/-- Every function on the integral Tate normal form scheme is a rational expression
in its generic coefficients a and b. -/
private theorem coefficients_generate : IntermediateField.adjoin ℂ ({a N, b N} : Set (K N)) = ⊤ := by
  let E := IntermediateField.adjoin ℂ ({a N, b N} : Set (K N))
  let L := AlgebraicClosure (K N)
  let i := IsScalarTower.toAlgHom ℂ (K N) L
  apply top_le_iff.mp
  intro x _
  have ha : a N ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hb : b N ∈ E := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hx : i x ∈ Set.range (algebraMap E L) := by
    apply (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := E) _).mpr
    intro σ
    have h := hom_ext N ((σ.restrictScalars ℂ).toAlgHom.comp i) i
      (σ.commutes (⟨a N, ha⟩ : E)) (σ.commutes (⟨b N, hb⟩ : E))
    exact AlgHom.congr_fun h x
  obtain ⟨y, hy⟩ := hx
  have he : (y : (K N)) = x := i.injective hy
  exact he ▸ y.property

/-- Evaluating the global sections at the complex period points. -/
private def evaluate : Γ(Y N, ⊤) →+* (ℍ → ℂ) :=
  RingHom.pi fun τ ↦ ((complexPoint N τ).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private theorem evaluate_injective : Function.Injective (evaluate N) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  apply eq_zero_of_basicOpen_eq_bot
  apply (TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp
  intro hne
  obtain ⟨τ, hτ⟩ := (denseRange_uniformizedPoint N).exists_mem_open
    ((Y N).basicOpen f).isOpen hne
  change IsLocalRing.closedPoint ℂ ∈ (complexPoint N τ) ⁻¹ᵁ (Y N).basicOpen f at hτ
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine'] at hτ
  have h0 : evaluate N f τ = 0 := congrFun (RingHom.mem_ker.mp hf) τ
  change (Scheme.ΓSpecIso (.of ℂ)).hom ((complexPoint N τ).appTop f) = 0 at h0
  rw [h0, PrimeSpectrum.basicOpen_zero] at hτ
  exact hτ

private abbrev R := ULift.{0} WeierstrassCurve.UniversalTate.Ring

/-- Evaluation of a universal Tate coefficient at a period with the marked point c = 1/N. -/
def atPeriod (τ : ℍ) : R →+* ℂ :=
  (Spec.preimage (gamma1QuotientEquivYOnePoints N Fact.out ⟦τ⟧ ≫ yOneι N)).hom

def universalPair : Fin 2 → R := ![curveULift.j, TateGenerators.frickeNumerator]
def pair : Fin 2 → (K N) := fun i ↦ coordinates N (universalPair i)

private abbrev coeffMap : (Y N) ⟶ Spec (.of R) := prod.snd ≫ yOneι N
private def sections : R →+* Γ(Y N, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ (coeffMap N).appTop).hom
private instance : Algebra ℂ Γ(Y N, ⊤) := (Scheme.Modules.baseRingToGlobalSections ℂ (Y N)).toAlgebra

omit [NeZero N] [Fact (4 ≤ N)] in
private theorem point_apply {L : Type} [Field L] (p : Spec (.of L) ⟶ (Y N)) (r : R) :
    ((Scheme.ΓSpecIso _).hom (p.appTop ((sections N) r))) = Spec.preimage (p ≫ (coeffMap N)) r := by
  have h := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (p ≫ (coeffMap N)))
  rw [Spec.map_preimage, Scheme.Hom.comp_appTop] at h
  have he := congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f ≫ (Scheme.ΓSpecIso (.of L)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at he
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of L ↦ f r) he.symm

private theorem germ_sections (r : R) : (Y N).germToFunctionField ⊤ ((sections N) r) = coordinates N r := by
  have h := point_apply N (generic N) r
  have e : (generic N).appTop = (Y N).germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso (.of (K N))).inv := by
    rw [generic, Scheme.fromSpecStalk_appTop]
    simp
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [e, CommRingCat.comp_apply, Iso.inv_hom_id_apply] at h
  exact h

omit [NeZero N] in
private theorem eval_sections (τ : ℍ) (r : R) :
    (evaluate N) ((sections N) r) τ = atPeriod N τ r := by
  have h := point_apply N ((complexPoint N) τ) r
  simpa [evaluate, complexPoint, coeffMap, atPeriod]
    using h

/-- The regular function obtained by evaluating a polynomial in the two universal functions. -/
private def sectionPolynomial (P : MvPolynomial (Fin 2) ℂ) : Γ(Y N, ⊤) :=
  MvPolynomial.aeval (fun i ↦ (sections N) (universalPair i)) P

private theorem germ_polynomial (P : MvPolynomial (Fin 2) ℂ) :
    (Y N).germToFunctionField ⊤ ((sectionPolynomial N) P) = MvPolynomial.aeval (pair N) P := by
  let φ : Γ(Y N, ⊤) →ₐ[ℂ] K N :=
    ⟨((Y N).germToFunctionField ⊤).hom, fun _ ↦ rfl⟩
  change φ (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  exact congrArg MvPolynomial.aeval (funext fun i ↦ germ_sections N (universalPair i))

omit [NeZero N] in
private theorem eval_polynomial (P : MvPolynomial (Fin 2) ℂ) (τ : ℍ) :
    (evaluate N) ((sectionPolynomial N) P) τ =
      MvPolynomial.aeval (fun i ↦ atPeriod N τ (universalPair i)) P := by
  let ev : Γ(Y N, ⊤) →ₐ[ℂ] ℂ :=
    ⟨(Pi.evalRingHom (fun _ : ℍ ↦ ℂ) τ).comp (evaluate N), fun c ↦ by
      change ((complexPoint N τ).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom)
        (Scheme.Modules.baseRingToGlobalSections ℂ (Y N) c) = c
      have hτ : complexPoint N τ ≫ ((Y N) ↘ Spec (.of ℂ)) = 𝟙 _ := prod.lift_fst _ _
      have hτ' : ((Y N) ↘ Spec (.of ℂ)).appTop ≫ (complexPoint N τ).appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, hτ, Scheme.Hom.id_appTop]
      rw [Scheme.Modules.baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
        ← Category.assoc, hτ']
      simp⟩
  change ev (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  exact congrArg MvPolynomial.aeval (funext fun i ↦ (eval_sections N) τ (universalPair i))

/-- A complex polynomial vanishes at the two generic modular functions exactly when it vanishes
on the complex period family. Both universal functions are regular on the modular open. -/
theorem relation_iff_atPeriod (P : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.aeval (pair N) P = 0 ↔
      ∀ τ, MvPolynomial.aeval (fun i ↦ atPeriod N τ (universalPair i)) P = 0 := by
  have hg := (germ_polynomial N) P
  have hp := (eval_polynomial N) P
  rw [← hg, map_eq_zero_iff _ ((Y N).germToFunctionField_injective ⊤)]
  constructor
  · intro hs τ
    rw [← hp, hs, map_zero, Pi.zero_apply]
  · intro h
    apply (evaluate_injective N)
    ext τ
    simpa only [map_zero, Pi.zero_apply] using (hp τ).trans (h τ)

/-- Vanishing on the generic point detects vanishing on every complex period. -/
private theorem zero_at_period_of_generic_zero (r : R) (h : coordinates N r = 0) (τ : ℍ) :
    atPeriod N τ r = 0 := by
  rw [← (germ_sections N), map_eq_zero_iff _ ((Y N).germToFunctionField_injective ⊤)] at h
  rw [← (eval_sections N), h, map_zero, Pi.zero_apply]

open TateReconstruction

private local instance : CharZero (K N) := charZero_of_injective_ringHom (algebraMap ℂ (K N)).injective

private abbrev W : WeierstrassCurve (K N) := curveULift.map (coordinates N).hom

private theorem tate : (W N) = tateNormalForm (a N) (b N) := map_curveULift _

private theorem generic_j_ne_nat (hPeriod : ∀ τ, atPeriod N τ curveULift.j = TauCeti.ModularForm.j τ) (n : ℕ) : (W N).j ≠ (n : (K N)) := by
  intro h
  have hzero : coordinates N (curveULift.j - n) = 0 := by
    change (coordinates N).hom (curveULift.j - n) = 0
    rw [map_sub, map_natCast, ← WeierstrassCurve.map_j]
    exact sub_eq_zero.mpr h
  obtain ⟨τ, hτ⟩ := TauCeti.ModularForm.j_surjective ((n : ℂ) + 1)
  have hz := zero_at_period_of_generic_zero N _ hzero τ
  rw [map_sub, map_natCast, hPeriod, hτ] at hz
  simp at hz

private theorem regular_parameters (hPeriod : ∀ τ, atPeriod N τ curveULift.j = TauCeti.ModularForm.j τ) : (b N) ≠ 0 ∧ (W N).Δ ≠ 0 ∧ (W N).c₄ ≠ 0 ∧ (W N).c₆ ≠ 0 := by
  have hd := (W N).isUnit_Δ
  have hb := isUnit_of_isUnit_tateNormalForm_Δ ((tate N) ▸ hd)
  refine ⟨hb.ne_zero, hd.ne_zero, ?_, ?_⟩
  · exact fun h ↦ generic_j_ne_nat N hPeriod 0 (by simpa using (W N).j_eq_zero h)
  · intro h
    apply generic_j_ne_nat N hPeriod 1728
    have hc := (W N).c_relation
    rw [h, zero_pow (by decide : 2 ≠ 0), sub_zero] at hc
    rw [(W N).j_eq, ← hc, mul_comm (1728 : (K N)) (W N).Δ, ← mul_assoc, inv_mul_cancel₀ hd.ne_zero, one_mul]
    norm_num

private theorem pair_zero : (pair N) 0 = jInvariant (W N) := by
  change (coordinates N).hom curveULift.j = _
  rw [← WeierstrassCurve.map_j, WeierstrassCurve.j_eq, jInvariant, div_eq_inv_mul]

private theorem pair_one : (pair N) 1 = -markedInvariant (W N) := by
  change (coordinates N).hom TateGenerators.frickeNumerator = _
  rw [TateGenerators.frickeNumerator, map_mul, map_mul, map_mul, map_neg, ← WeierstrassCurve.map_b₂,
    ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_c₆, ← WeierstrassCurve.coe_inv_map_Δ',
    Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', markedInvariant]
  ring

/-- The two normalized modular invariants generate the geometric function field over ℂ. -/
theorem generated_of_period_j (hPeriod : ∀ τ, atPeriod N τ curveULift.j = TauCeti.ModularForm.j τ) :
    IntermediateField.adjoin ℂ (Set.range (pair N)) = ⊤ := by
  let L := IntermediateField.adjoin ℂ (Set.range (pair N))
  have h₀ : jInvariant (W N) ∈ L := (pair_zero N) ▸ IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩
  have h₁ : markedInvariant (W N) ∈ L := by
    have h : (pair N) 1 ∈ L := IntermediateField.subset_adjoin ℂ _ ⟨1, rfl⟩
    rwa [pair_one N, neg_mem_iff] at h
  have hle : IntermediateField.adjoin ℚ ({jInvariant (W N), markedInvariant (W N)} : Set (K N)) ≤
      L.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (rfl | h)
    · exact h₀
    · rcases h with rfl
      exact h₁
  obtain ⟨hb, hd, h₄, h₆⟩ := regular_parameters N hPeriod
  rw [(tate N)] at hd h₄ h₆
  obtain ⟨ha, hb'⟩ := coordinates_mem_adjoin (a N) (b N) hb hd h₄ h₆
  rw [← (tate N)] at ha hb'
  apply top_le_iff.mp
  have hg : IntermediateField.adjoin ℂ ({a N, b N} : Set (K N)) = ⊤ := coefficients_generate N
  rw [← hg]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (rfl | h)
  · exact hle ha
  · rcases h with rfl
    exact hle hb'

end
end Remark35ComplexTate
