import X1191.PrimeModuli
import X1191.TateReconstruction
import X1191.TateGenerators
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-! Generic Tate coordinates and their polynomial relations on the fine rational modular open. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open TauCeti.AlgebraicGeometry.UniversalTate WeierstrassCurve WeierstrassCurve.UniversalTate
open UpperHalfPlane

namespace X1191.PrimeModuliTate
open PrimeModuli

noncomputable section

variable (N : ℕ) [NeZero N] [Fact (4 ≤ N)]

abbrev generic : Spec (.of (PrimeModuli.K N)) ⟶ (PrimeModuli.Y N) := (PrimeModuli.Y N).fromSpecStalk (genericPoint (PrimeModuli.Y N))

/-- The universal coefficient-ring map at the generic point of the rational moduli curve. -/
def coordinates := Spec.preimage (generic N ≫ prod.snd ≫ yOneι N)

def a : (PrimeModuli.K N) := coordinates N curveULift.a₁
def b : (PrimeModuli.K N) := coordinates N curveULift.a₃

/-- Maps out of the rational function field agree if they agree on the two Tate parameters. -/
theorem hom_ext {L : Type} [Field L] (f g : (PrimeModuli.K N) →+* L) (ha : f (a N) = g (a N)) (hb : f (b N) = g (b N)) :
    f = g := by
  change (CommRingCat.ofHom f).hom = (CommRingCat.ofHom g).hom
  rw [← CommRingCat.hom_ext_iff]
  apply Spec.map_injective
  rw [← cancel_mono (generic N)]
  apply prod.hom_ext
  · apply Spec.preimage_injective
    apply CommRingCat.hom_ext
    exact RingHom.ext_rat _ _
  · rw [← cancel_mono (yOneι N)]
    have h := ringHom_ext_uLift (f := f.comp (coordinates N).hom) (g := g.comp (coordinates N).hom) ha hb
    simp only [Category.assoc]
    rw [← Spec.map_preimage (generic N ≫ prod.snd ≫ yOneι N), ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext h)

/-- Every rational function on the integral Tate normal form scheme is a rational expression
in its generic coefficients a and b. -/
theorem coefficients_generate : IntermediateField.adjoin ℚ ({a N, b N} : Set (PrimeModuli.K N)) = ⊤ := by
  let E := IntermediateField.adjoin ℚ ({a N, b N} : Set (PrimeModuli.K N))
  let L := AlgebraicClosure (PrimeModuli.K N)
  let i := algebraMap (PrimeModuli.K N) L
  apply top_le_iff.mp
  intro x _
  have ha : a N ∈ E := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hb : b N ∈ E := IntermediateField.subset_adjoin ℚ _ (by simp)
  have hx : i x ∈ Set.range (algebraMap E L) := by
    apply (TauCeti.IsAlgClosed.mem_range_algebraMap_iff_fixed (K := E) _).mpr
    intro σ
    have h := hom_ext N (σ.toRingHom.comp i) i (σ.commutes (⟨a N, ha⟩ : E)) (σ.commutes (⟨b N, hb⟩ : E))
    exact RingHom.congr_fun h x
  obtain ⟨y, hy⟩ := hx
  have he : (y : (PrimeModuli.K N)) = x := i.injective hy
  exact he ▸ y.property

/-- Evaluating the rational global sections at the complex period points. -/
def evaluate : Γ(PrimeModuli.Y N, ⊤) →+* (ℍ → ℂ) :=
  RingHom.pi fun τ ↦ ((complexPoint N τ).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

theorem evaluate_injective : Function.Injective (evaluate N) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  apply eq_zero_of_basicOpen_eq_bot
  apply (TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).mp
  intro hne
  obtain ⟨τ, hτ⟩ := (denseRange_uniformizedPoint N).exists_mem_open
    ((PrimeModuli.Y N).basicOpen f).isOpen hne
  change IsLocalRing.closedPoint ℂ ∈ (complexPoint N τ) ⁻¹ᵁ (PrimeModuli.Y N).basicOpen f at hτ
  rw [Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine'] at hτ
  have h0 : evaluate N f τ = 0 := congrFun (RingHom.mem_ker.mp hf) τ
  change (Scheme.ΓSpecIso (.of ℂ)).hom ((complexPoint N τ).appTop f) = 0 at h0
  rw [h0, PrimeSpectrum.basicOpen_zero] at hτ
  exact hτ

abbrev R := ULift.{0} WeierstrassCurve.UniversalTate.Ring

/-- Evaluation of a universal Tate coefficient at a period with the marked point c = 1/N. -/
def atPeriod (τ : ℍ) : R →+* ℂ :=
  (Spec.preimage (gamma1QuotientEquivYOnePoints N Fact.out ⟦τ⟧ ≫ yOneι N)).hom

def universalPair : Fin 2 → R := ![curveULift.j, TateGenerators.frickeNumerator]
def pair : Fin 2 → (PrimeModuli.K N) := fun i ↦ coordinates N (universalPair i)

private abbrev coeffMap : (PrimeModuli.Y N) ⟶ Spec (.of R) := prod.snd ≫ yOneι N
def sections : R →+* Γ(PrimeModuli.Y N, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ (coeffMap N).appTop).hom
private instance : Algebra ℚ Γ(PrimeModuli.Y N, ⊤) := (Scheme.Modules.baseRingToGlobalSections ℚ (PrimeModuli.Y N)).toAlgebra

omit [NeZero N] [Fact (4 ≤ N)] in
private theorem point_apply {L : Type} [Field L] (p : Spec (.of L) ⟶ (PrimeModuli.Y N)) (r : R) :
    ((Scheme.ΓSpecIso _).hom (p.appTop ((sections N) r))) = Spec.preimage (p ≫ (coeffMap N)) r := by
  have h := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (p ≫ (coeffMap N)))
  rw [Spec.map_preimage, Scheme.Hom.comp_appTop] at h
  have he := congrArg (fun f : CommRingCat.of R ⟶ _ ↦ f ≫ (Scheme.ΓSpecIso (.of L)).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at he
  exact congrArg (fun f : CommRingCat.of R ⟶ CommRingCat.of L ↦ f r) he.symm

theorem germ_sections (r : R) : (PrimeModuli.Y N).germToFunctionField ⊤ ((sections N) r) = coordinates N r := by
  have h := point_apply N (generic N) r
  have e : (generic N).appTop = (PrimeModuli.Y N).germToFunctionField ⊤ ≫ (Scheme.ΓSpecIso (.of (PrimeModuli.K N))).inv := by
    rw [generic, Scheme.fromSpecStalk_appTop]
    simp
    exact (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [e, CommRingCat.comp_apply, Iso.inv_hom_id_apply] at h
  exact h

theorem eval_sections (τ : ℍ) (r : R) :
    (evaluate N) ((sections N) r) τ = atPeriod N τ r := by
  have h := point_apply N ((complexPoint N) τ) r
  simpa [evaluate, complexPoint, coeffMap, atPeriod]
    using h

/-- The regular function obtained by evaluating a polynomial in the two universal functions. -/
def sectionPolynomial (P : MvPolynomial (Fin 2) ℚ) : Γ(PrimeModuli.Y N, ⊤) :=
  MvPolynomial.aeval (fun i ↦ (sections N) (universalPair i)) P

theorem germ_polynomial (P : MvPolynomial (Fin 2) ℚ) :
    (PrimeModuli.Y N).germToFunctionField ⊤ ((sectionPolynomial N) P) = MvPolynomial.aeval (pair N) P := by
  let φ := ((PrimeModuli.Y N).germToFunctionField ⊤).hom.toRatAlgHom
  change φ (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  exact congrArg MvPolynomial.aeval (funext fun i ↦ germ_sections N (universalPair i))

theorem eval_polynomial (P : MvPolynomial (Fin 2) ℚ) (τ : ℍ) :
    (evaluate N) ((sectionPolynomial N) P) τ =
      MvPolynomial.aeval (fun i ↦ atPeriod N τ (universalPair i)) P := by
  let ev := ((Pi.evalRingHom (fun _ : ℍ ↦ ℂ) τ).comp (evaluate N)).toRatAlgHom
  change ev (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  exact congrArg MvPolynomial.aeval (funext fun i ↦ (eval_sections N) τ (universalPair i))

/-- A rational polynomial vanishes at the two generic modular functions exactly when it vanishes
on the complex period family. Both universal functions are regular on the modular open. -/
theorem relation_iff_atPeriod (P : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.aeval (pair N) P = 0 ↔
      ∀ τ, MvPolynomial.aeval (fun i ↦ atPeriod N τ (universalPair i)) P = 0 := by
  have hg := (germ_polynomial N) P
  have hp := (eval_polynomial N) P
  rw [← hg, map_eq_zero_iff _ ((PrimeModuli.Y N).germToFunctionField_injective ⊤)]
  constructor
  · intro hs τ
    rw [← hp, hs, map_zero, Pi.zero_apply]
  · intro h
    apply (evaluate_injective N)
    ext τ
    simpa only [map_zero, Pi.zero_apply] using (hp τ).trans (h τ)

/-- Vanishing on the rational generic point detects vanishing on every complex period. -/
theorem zero_at_period_of_generic_zero (r : R) (h : coordinates N r = 0) (τ : ℍ) :
    atPeriod N τ r = 0 := by
  rw [← (germ_sections N), map_eq_zero_iff _ ((PrimeModuli.Y N).germToFunctionField_injective ⊤)] at h
  rw [← (eval_sections N), h, map_zero, Pi.zero_apply]

open TateReconstruction

private theorem changeAlgebra {A B : Algebra ℚ (PrimeModuli.K N)} {s : Set (PrimeModuli.K N)}
    (h : @IntermediateField.adjoin ℚ _ (PrimeModuli.K N) _ A s = ⊤) :
    @IntermediateField.adjoin ℚ _ (PrimeModuli.K N) _ B s = ⊤ := by
  cases Subsingleton.elim A B
  exact h

section
private local instance : CharZero (PrimeModuli.K N) := charZero_of_injective_ringHom (algebraMap ℚ (PrimeModuli.K N)).injective

private abbrev W : WeierstrassCurve (PrimeModuli.K N) := curveULift.map (coordinates N).hom

private theorem tate : (W N) = tateNormalForm (a N) (b N) := map_curveULift _

private theorem generic_j_ne_nat (hPeriod : ∀ τ, atPeriod N τ curveULift.j = TauCeti.ModularForm.j τ) (n : ℕ) : (W N).j ≠ (n : (PrimeModuli.K N)) := by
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
    rw [(W N).j_eq, ← hc, mul_comm (1728 : (PrimeModuli.K N)) (W N).Δ, ← mul_assoc, inv_mul_cancel₀ hd.ne_zero, one_mul]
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

private theorem generated_aux (hPeriod : ∀ τ, atPeriod N τ curveULift.j = TauCeti.ModularForm.j τ) : IntermediateField.adjoin ℚ (Set.range (pair N)) = ⊤ := by
  let L := IntermediateField.adjoin ℚ (Set.range (pair N))
  have h₀ : jInvariant (W N) ∈ L := (pair_zero N) ▸ IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
  have h₁ : markedInvariant (W N) ∈ L := by
    have h : (pair N) 1 ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    rwa [pair_one N, neg_mem_iff] at h
  have hle : IntermediateField.adjoin ℚ ({jInvariant (W N), markedInvariant (W N)} : Set (PrimeModuli.K N)) ≤ L := by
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
  have hg : IntermediateField.adjoin ℚ ({a N, b N} : Set (PrimeModuli.K N)) = ⊤ := changeAlgebra N (coefficients_generate N)
  rw [← hg]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ (rfl | h)
  · exact hle ha
  · rcases h with rfl
    exact hle hb'

end

/-- The actual rational function field of `Y₁(N)` is generated by the two functions
whose evaluations give `j` and the marked Fricke numerator. -/
theorem generated_of_period_j (hPeriod : ∀ τ, atPeriod N τ curveULift.j = TauCeti.ModularForm.j τ) : IntermediateField.adjoin ℚ (Set.range (pair N)) = ⊤ :=
  changeAlgebra N (generated_aux N hPeriod)


end
end X1191.PrimeModuliTate
