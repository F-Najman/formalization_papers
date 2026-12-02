import IgusaPrincipalMassEichler
import SectionFiveGeneralDegree

/-! # The Γ₁ supersingular gonality estimate at every good prime (Corollary 3.3) -/

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti TauCeti.AlgebraicGeometry EllipticCurveGeom
open NajmanSupersingular NajmanSupersingular.YOneModel IgusaPrincipalMass SectionFive

namespace TheoremTwelve
noncomputable section

variable {K : Type} [Field K] {N : ℕ} [NeZero N] (hN : (N : K) ≠ 0) (hn : 4 ≤ N)

/-- The j-invariant of a classified Γ₁ marking recovers its underlying geometric class. -/
theorem classified_j (W : WeierstrassCurve K) [W.IsElliptic]
    (x : gammaOneClassifiedPoints W hN hn) :
    (Scheme.ΓSpecIso (.of K)).hom (x.val.appTop (levelFamily N (baseField K)).curve.j) = W.j := by
  obtain ⟨α,hα⟩ := x.property
  let f := (ModuliProblem.gammaOneRepresentableBy
    (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) hn).homEquiv.symm α
  rw [← hα]
  change (Scheme.ΓSpecIso (.of K)).hom (f.base.appTop (levelFamily N (baseField K)).curve.j) = W.j
  rw [appTop_j_of_isPullback f.isPullback f.zero_total]
  change (Scheme.ΓSpecIso (.of K)).hom W.toEllipticCurveGeom.j = W.j
  rw [W.j_toEllipticCurveGeom, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K]

/-- Classified Γ₁ sections for one representative of each supersingular j-invariant. -/
abbrev SupersingularMarkings := Σ j : SupersingularJ K p,
  gammaOneClassifiedPoints (representative j).equation hN hn

def markingEmbedding : SupersingularMarkings hN hn p ↪ (baseField K ⟶ geometricCurve N K) where
  toFun x := x.2.val
  inj' := by
    rintro ⟨j,x⟩ ⟨l,y⟩ h
    change x.val = y.val at h
    let value (z : baseField K ⟶ geometricCurve N K) : K :=
      (Scheme.ΓSpecIso (.of K)).hom (z.appTop (levelFamily N (baseField K)).curve.j)
    have H : j.val = l.val :=
      (representative_j j).symm.trans ((classified_j hN hn _ x).symm.trans
        ((congrArg value h).trans ((classified_j hN hn _ y).trans (representative_j l))))
    obtain rfl : j = l := Subtype.ext H
    exact congrArg (Sigma.mk j) (Subtype.ext h)

omit [Fact p.Prime] [CharP K p] in
private theorem finite_markings (j : SupersingularJ K p) :
    Finite (gammaOneClassifiedPoints (representative j).equation hN hn) := by
  apply Nat.finite_of_card_ne_zero
  have H := card_gammaOneClassifiedPoints (representative j).equation hN hn
  have hpos : (0 : ℚ) < (ArithmeticFunction.jordanTotient 2 N : ℚ) := by
    exact_mod_cast ArithmeticFunction.jordanTotient_pos (k := 2) (by decide) (NeZero.ne N)
  have hden : (0 : ℚ) < Nat.card (representative j).equation.autGroup := by exact_mod_cast Nat.card_pos
  intro h
  rw [h, Nat.cast_zero] at H
  exact (div_pos hpos hden).ne' H.symm

omit [Fact p.Prime] [CharP K p] in
/-- Summing the marked Γ₁ fibres uses the Eichler mass once, before the agreement estimate. -/
theorem card_markings_of_mass [Fintype (SupersingularJ K p)]
    (hmass : eichlerMass K p = ((p : ℚ)-1)/24) :
    (Nat.card (SupersingularMarkings hN hn p) : ℚ) = ((p:ℚ)-1)*primitiveCount N / 24 := by
  classical
  let J := SupersingularJ K p
  let W (j : J) := (representative j).equation
  let M (j : J) := gammaOneClassifiedPoints (W j) hN hn
  let (j : J) : Finite (M j) := finite_markings hN hn p j
  let (j : J) : Fintype (M j) := Fintype.ofFinite _
  change (Nat.card (Σ j : J, M j) : ℚ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  have h (j : J) : (Nat.card (M j) : ℚ) = primitiveCount N * (1 / (Nat.card (W j).autGroup : ℚ)) := by
    rw [card_gammaOneClassifiedPoints (W j) hN hn, ← primitiveCount_eq_jordanTotient (n := N) (by omega)]
    push_cast
    ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  change (primitiveCount N : ℚ) * eichlerMass K p = _
  rw [hmass]
  ring

/-- All geometric supersingular noncuspidal points of Y₁(N), expressed as families
classified by the fine moduli scheme. -/
abbrev SupersingularSections :=
  {z : baseField K ⟶ geometricCurve N K // ∃ W : SupersingularModel K p,
    z ∈ gammaOneClassifiedPoints W.equation hN hn}

def sectionsEquivMarkings : SupersingularMarkings hN hn p ≃ SupersingularSections hN hn p :=
  Equiv.ofBijective (fun t ↦ ⟨t.2.val, representative t.1, t.2.property⟩) ⟨
    fun _ _ e ↦ (markingEmbedding hN hn p).injective (congrArg Subtype.val e), by
    rintro ⟨z,W,α,hα⟩
    let j : SupersingularJ K p := ⟨W.equation.j, W, rfl⟩
    obtain ⟨g,hg⟩ := exists_modelHom_of_j_eq (representative_j j)
    let e := ModuliProblem.gammaOneRepresentableBy
      (hN := fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) hn
    let f := e.homEquiv.symm α
    refine ⟨⟨j, z, e.homEquiv (g ≫ f), ?_⟩, rfl⟩
    change (e.homEquiv.symm (e.homEquiv (g ≫ f))).base = z
    rw [Equiv.symm_apply_apply]
    change g.base ≫ f.base = z
    exact (congrArg (fun u : Spec (.of K) ⟶ Spec (.of K) ↦ u ≫ f.base) hg).trans
      ((Category.id_comp f.base).trans hα)⟩

omit [CharP K p] [Fact p.Prime] in
private theorem mass_single (s : SupersingularModel K p)
    (hj : ∀ t : SupersingularModel K p, t.equation.j = s.equation.j) :
    ∃ _ : Fintype (SupersingularJ K p), eichlerMass K p = 1 / (Nat.card s.equation.autGroup : ℚ) := by
  classical
  let j : SupersingularJ K p := ⟨s.equation.j, s, rfl⟩
  let : Unique (SupersingularJ K p) :=
    ⟨⟨j⟩, fun t ↦ Subtype.ext ((representative_j t).symm.trans (hj (representative t)))⟩
  refine ⟨inferInstance, ?_⟩
  rw [eichlerMass, automorphismMass, Fintype.sum_unique,
    card_autGroup_eq_of_j_eq (hj (representative default))]

private theorem mass_all_primes :
    ∃ _ : Fintype (SupersingularJ K p), eichlerMass K p = ((p : ℚ)-1)/24 := by
  classical
  by_cases hp : p = 2
  · subst p
    let s : SupersingularModel K 2 := ⟨binarySupersingular K, inferInstance, binarySupersingular_isSupersingular K⟩
    obtain ⟨f,h⟩ := mass_single 2 s (fun t ↦
      (WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_two.mp t.supersingular).trans
      (WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_two.mp s.supersingular).symm)
    change eichlerMass K 2 = 1 / (Nat.card (binarySupersingular K).autGroup : ℚ) at h
    exact ⟨f,h.trans (by rw [card_autGroup_binarySupersingular]; norm_num)⟩
  by_cases hp3 : p = 3
  · subst p
    let : NeZero (2 : K) := ⟨(not_congr (CharP.cast_eq_zero_iff K 3 2)).mpr (by decide)⟩
    let s : SupersingularModel K 3 := ⟨ternarySupersingular K, inferInstanceAs (TauCeti.CurveX3SubX.curve K).IsElliptic,
      ternarySupersingular_isSupersingular K⟩
    obtain ⟨f,h⟩ := mass_single 3 s (fun t ↦
      (WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_three.mp t.supersingular).trans
      (WeierstrassCurve.isSupersingular_iff_j_eq_zero_of_char_three.mp s.supersingular).symm)
    change eichlerMass K 3 = 1 / (Nat.card (ternarySupersingular K).autGroup : ℚ) at h
    exact ⟨f,h.trans (by rw [card_autGroup_ternarySupersingular]; norm_num)⟩
  have prime := (Fact.out : p.Prime)
  have hgt : 3 < p := by have := prime.two_le; omega
  have h2K : (2 : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p 2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3K : (3 : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p 3)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hgt)
  have ho := prime.mod_two_eq_one_iff_ne_two.mpr hp
  have H : p = 2*((p-1)/2)+1 := by omega
  have := finite_supersingularJ_of_deuring H h2K h3K
  let : Fintype (SupersingularJ K p) := Fintype.ofFinite _
  exact ⟨inferInstance, eichlerMass_of_deuring H h2K h3K⟩

/-- Lemma 3.2, including exhaustion of the geometric supersingular j-fibres. -/
theorem card_supersingularSections :
    (Nat.card (SupersingularSections hN hn p) : ℚ) = ((p:ℚ)-1)*primitiveCount N / 24 := by
  classical
  obtain ⟨f,hm⟩ := mass_all_primes (K := K) p
  rw [← Nat.card_congr (sectionsEquivMarkings hN hn p)]
  exact card_markings_of_mass hN hn p hm

omit [IsAlgClosed K] in
theorem frobenius_agrees_on_supersingularSections (hc : p.Coprime N) (t : SupersingularSections hN hn p) :
    t.val ≫ frobeniusPower N K p 2 = t.val ≫ (diamondIso (baseField K) hn p hc).hom := by
  obtain ⟨W,hW⟩ := t.property
  exact agreement_of_mem_gammaOneClassifiedPoints p _ W.supersingular hN hn hc ⟨t.val,hW⟩

/-- Corollary 3.3, the Γ₁ case of Theorem 1.2, on the function field of the integral
fine modular curve over an algebraically closed field of characteristic p. -/
theorem gammaOne_gonality_bound (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hN : 4 ≤ N) (hp : ¬ p ∣ N) (K : Type) [Field K] [CharP K p] [IsAlgClosed K]
    [IsIntegral (geometricCurve N K)] :
    (p-1)*primitiveCount N ≤ (24*(p^2+1))*gonality K (geometricCurve N K).functionField := by
  classical
  have prime := (Fact.out : p.Prime)
  have hnK : (N : K) ≠ 0 := (not_congr (CharP.cast_eq_zero_iff K p N)).mpr hp
  let S := SupersingularSections hnK hN p
  have count := card_supersingularSections hnK hN p
  have hpos : 0 < primitiveCount N := primitiveCount_pos (by omega)
  have hpQ : (1:ℚ) < p := by exact_mod_cast prime.one_lt
  let : Finite S := Nat.finite_of_card_ne_zero (fun hz ↦ by
    change Nat.card (SupersingularSections hnK hN p) = 0 at hz
    rw [hz, Nat.cast_zero] at count
    exact (show (0:ℚ) < ((p:ℚ)-1)*primitiveCount N / 24 by positivity).ne' count.symm)
  let g : baseField K ⟶ baseField (ZMod p) := Spec.map (CommRingCat.ofHom (ZMod.castHom (dvd_refl p) K))
  have hc : Nat.card (ZMod p) = p^1 := by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]
  have hcop := prime.coprime_iff_not_dvd.mpr hp
  have he := card_gammaOneAgreement_le_mul_gonality p g hc hnK hN hcop
    (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ (baseField K ⟶ geometricCurve N K))
    (fun t ↦ by
      obtain ⟨W,hW⟩ := t.property
      exact section_of_mem_gammaOneClassifiedPoints _ hnK hN ⟨t.val,hW⟩)
    (frobenius_agrees_on_supersingularSections hnK hN p hcop)
  have hr : (Nat.card (SupersingularSections hnK hN p) : ℚ) ≤
      ((p:ℚ)^2+1)*gonality K (geometricCurve N K).functionField := by exact_mod_cast he
  rw [count] at hr
  have hq := (div_le_iff₀ (by norm_num : (0 : ℚ)<24)).mp hr
  rw [← Nat.cast_one, ← Nat.cast_sub prime.one_le] at hq
  exact_mod_cast (show (((p-1 : ℕ) : ℚ))*primitiveCount N ≤
    (24*((p:ℚ)^2+1))*gonality K (geometricCurve N K).functionField by apply hq.trans_eq; push_cast; ring)

#print axioms card_supersingularSections
#print axioms frobenius_agrees_on_supersingularSections
#print axioms markingEmbedding
#print axioms card_markings_of_mass
#print axioms gammaOne_gonality_bound

end
end TheoremTwelve
