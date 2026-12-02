import IgusaPrincipalMassQuotient
import IgusaPrincipalMassPairingInvariant
import SupersingularGonality

/-!
# Lemma 7.2 on the actual full-level modular scheme

The geometric supersingular points in the prescribed Weil-pairing fibre of
the Tau Ceti modular scheme are partitioned by their geometric j-invariant.
The Eichler mass identity then gives the exact cardinality. The checked
characteristic-two and characteristic-three masses give unconditional
specializations.
-/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj MulAction
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve NajmanSupersingular
open scoped MatrixGroups

namespace IgusaPrincipalMass

noncomputable section

universe u

variable {K : Type u} [Field K]

/-- An elliptic Weierstrass model of a geometric supersingular elliptic curve. -/
structure SupersingularModel (K : Type u) [Field K] (p : ℕ) where
  equation : WeierstrassCurve K
  elliptic : equation.IsElliptic
  supersingular : equation.IsSupersingular p

attribute [instance] SupersingularModel.elliptic

/-- The actual geometric supersingular isomorphism classes, indexed by their j-invariants. -/
abbrev SupersingularJ (K : Type u) [Field K] (p : ℕ) :=
  Set.range (fun s : SupersingularModel K p ↦ s.equation.j)

/-- A Weierstrass representative at a supersingular j-invariant over an algebraically closed
field. -/
def representative {p : ℕ} (j : SupersingularJ K p) : SupersingularModel K p :=
  j.property.choose

@[simp]
theorem representative_j {p : ℕ} (j : SupersingularJ K p) :
    (representative j).equation.j = j.val :=
  j.property.choose_spec

variable [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
variable (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (ζ : Additive (rootsOfUnity N K))

private abbrev X := weierstrassEllObj W
private abbrev P := ModuliProblem.gamma (Spec (.of K)) N

private instance orientedAction : MulAction (VerticalAut (X W)) (OrientedLevel W N hN ζ) where
  smul g x := ⟨g • x.val, by
    have hg : g.val.asIso.inv.base = 𝟙 (Spec (.of K)) :=
      congrArg (fun a : Aut (X W).base ↦ a.asIso.hom) (g⁻¹ : VerticalAut (X W)).property
    change fullLevelWeilPairing W N hN ((P N).map g.val.asIso.inv.op x.val) = ζ
    exact (fullLevelWeilPairing_map g.val.asIso.inv hg N hN x.val).trans x.property⟩
  one_smul x := Subtype.ext (one_smul (VerticalAut (X W)) x.val)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.val)

private theorem eq_one_of_oriented_smul_eq_self (hlevel : 3 ≤ N)
    (g : VerticalAut (X W)) (x : OrientedLevel W N hN ζ) (hx : g • x = x) : g = 1 :=
  eq_one_of_smul_eq_self_gamma (X W) N
    (fun s ↦ (Spec.natCast_residueField_ne_zero_iff s).mpr hN) hlevel g x.val
    (congrArg Subtype.val hx)

/-- Points in the fixed Weil-pairing fibre on the actual modular scheme which have a
specified underlying elliptic curve. -/
abbrev fixedCurvePoints :=
  Set.range (fun α : OrientedLevel W N hN ζ ↦ classifyFullLevel α.val)

private theorem classify_eq_iff_orbit (hlevel : 3 ≤ N) (α β : OrientedLevel W N hN ζ) :
    classifyFullLevel α.val = classifyFullLevel β.val ↔
      orbitRel (VerticalAut (X W)) (OrientedLevel W N hN ζ) α β := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ :=
      (classifyFullLevel_eq_iff hN hlevel rfl rfl α.val β.val (𝟙 _)).mp
        (h.trans (Category.id_comp _).symm)
    have : IsIso f := (EllObj.isIso_iff_isIso_base _ _).mpr
      (hf ▸ inferInstanceAs (IsIso (𝟙 (X W).base)))
    let g : VerticalAut (X W) := ⟨Aut.of (asIso f), by
      apply Aut.ext
      apply Iso.ext
      exact hf⟩
    exact ⟨g⁻¹, Subtype.ext he⟩
  · rintro ⟨g, hg⟩
    have hf : g.val.asIso.inv.base = 𝟙 (X W).base :=
      congrArg (fun a : Aut (X W).base ↦ a.asIso.hom) (g⁻¹ : VerticalAut (X W)).property
    have he : (P N).map g.val.asIso.inv.op β.val = α.val := congrArg Subtype.val hg
    rw [← he, classifyFullLevel_map, hf]
    exact Category.id_comp _

/-- A fixed underlying elliptic curve contributes the automorphism orbits of its oriented
full-level structures. -/
def fixedCurvePointsEquivOrbits (hlevel : 3 ≤ N) :
    Orbits (VerticalAut (X W)) (OrientedLevel W N hN ζ) ≃ fixedCurvePoints W N hN ζ :=
  Equiv.ofBijective
    (Quotient.lift (fun x ↦ ⟨classifyFullLevel x.val, ⟨x, rfl⟩⟩)
      fun x y h ↦ Subtype.ext ((classify_eq_iff_orbit W N hN ζ hlevel x y).mpr h))
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y h ↦
      Quotient.sound ((classify_eq_iff_orbit W N hN ζ hlevel x y).mp (congrArg Subtype.val h)),
      fun ⟨_, x, rfl⟩ ↦ ⟨Quotient.mk _ x, rfl⟩⟩

private theorem finiteOrientedLevel (hlevel : 3 ≤ N) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Finite (OrientedLevel W N hN ζ) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_orientedLevel W N hN hlevel ζ hζ,
    IgusaGonality.two_mul_principalIndex_eq_card_SL hlevel]
  exact (Nat.card_pos (α := SL(2, ZMod N))).ne'

/-- The number of points above a fixed elliptic curve as a rational number. -/
theorem card_fixedCurvePoints (hlevel : 3 ≤ N) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    (Nat.card (fixedCurvePoints W N hN ζ) : ℚ) =
      (2 * IgusaGonality.principalIndex N) / Nat.card W.autGroup := by
  let := Finite.of_equiv W.autGroup (autGroupEquivVerticalAut W)
  let := finiteOrientedLevel W N hN ζ hlevel hζ
  have hc := card_mul_card_orbits_of_free (VerticalAut (X W)) (OrientedLevel W N hN ζ)
    (eq_one_of_oriented_smul_eq_self W N hN ζ hlevel)
  rw [Nat.card_congr (fixedCurvePointsEquivOrbits W N hN ζ hlevel),
    ← Nat.card_congr (autGroupEquivVerticalAut W), card_orientedLevel W N hN hlevel ζ hζ] at hc
  apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := W.autGroup)).ne')).mpr
  exact_mod_cast hc

variable {W} {N} {hN} {ζ}

omit [DecidableEq K] in
include hN in
/-- Equality of classified geometric points implies equality of the j-invariants of their
underlying elliptic curves. -/
theorem j_eq_of_classifyFullLevel_eq (hlevel : 3 ≤ N)
    {U V : WeierstrassCurve K} [U.IsElliptic] [V.IsElliptic]
    (α : (P N).obj (op (X U))) (β : (P N).obj (op (X V)))
    (h : classifyFullLevel α = classifyFullLevel β) : U.j = V.j := by
  obtain ⟨f, hf, -⟩ :=
    (classifyFullLevel_eq_iff hN hlevel rfl rfl α β (𝟙 _)).mp
      (h.trans (Category.id_comp _).symm)
  exact j_eq_of_modelHom f hf

variable (K) (p N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (ζ : Additive (rootsOfUnity N K))

/-- The geometric supersingular points on the fixed Weil-pairing fibre of the actual
full-level modular scheme. A supersingular point is classified by an elliptic, hence
noncuspidal, supersingular Weierstrass model. -/
abbrev SupersingularPoints :=
  {y : Spec (.of K) ⟶ fullLevelScheme K N //
    ∃ (s : SupersingularModel K p) (α : OrientedLevel s.equation N hN ζ),
      classifyFullLevel α.val = y}

theorem supersingularPoint_overField (hlevel : 3 ≤ N)
    (y : SupersingularPoints K p N hN ζ) :
    y.val ≫ (fullLevelSchemeOver K N hN hlevel).hom = 𝟙 _ := by
  obtain ⟨s, α, hα⟩ := y.property
  exact hα ▸ classifyFullLevel_comp_structure hN hlevel α.val

/-- The partition of the actual supersingular points by their j-invariants. -/
def supersingularPointsEquivSigma (hlevel : 3 ≤ N) :
    (Σ j : SupersingularJ K p, fixedCurvePoints (representative j).equation N hN ζ) ≃
      SupersingularPoints K p N hN ζ :=
  Equiv.ofBijective
    (fun ⟨j, x⟩ ↦ ⟨x.val, by
      obtain ⟨α, hα⟩ := x.property
      exact ⟨representative j, α, hα⟩⟩) ⟨by
    rintro ⟨j, x⟩ ⟨k, y⟩ h
    have hxy : x.val = y.val := congrArg Subtype.val h
    obtain ⟨α, hα⟩ := x.property
    obtain ⟨β, hβ⟩ := y.property
    have hjk : j = k := Subtype.ext
      ((representative_j j).symm.trans
        ((j_eq_of_classifyFullLevel_eq (hN := hN) hlevel α.val β.val
          (hα.trans (hxy.trans hβ.symm))).trans (representative_j k)))
    subst k
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hxy)), by
    rintro ⟨y, s, α, hα⟩
    let j : SupersingularJ K p := ⟨s.equation.j, ⟨s, rfl⟩⟩
    obtain ⟨f, hf⟩ := exists_modelHom_of_j_eq (representative_j j)
    let β : OrientedLevel (representative j).equation N hN ζ :=
      ⟨(P N).map f.op α.val, (fullLevelWeilPairing_map f hf N hN α.val).trans α.property⟩
    have hβ : classifyFullLevel β.val = y :=
      (classifyFullLevel_map f α.val).trans
        ((congrArg (· ≫ classifyFullLevel α.val) hf).trans ((Category.id_comp _).trans hα))
    exact ⟨⟨j, ⟨y, ⟨β, hβ⟩⟩⟩, rfl⟩⟩

variable [Fintype (SupersingularJ K p)]

/-- The Eichler mass of the actual geometric supersingular elliptic curves. -/
def eichlerMass : ℚ :=
  automorphismMass (fun j : SupersingularJ K p ↦ (representative j).equation.autGroup)

/-- **Lemma 7.2, from the Eichler mass identity.** The count is on the actual modular scheme
and uses the actual Weil pairing on its geometric level structures. -/
theorem card_supersingularPoints_of_eichler (hlevel : 3 ≤ N)
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hmass : eichlerMass K p = ((p : ℚ) - 1) / 24) :
    (Nat.card (SupersingularPoints K p N hN ζ) : ℚ) =
      ((p : ℚ) - 1) * IgusaGonality.principalIndex N / 12 := by
  classical
  let A (j : SupersingularJ K p) : Type u := VerticalAut (X (representative j).equation)
  let L (j : SupersingularJ K p) : Type (u + 1) := OrientedLevel (representative j).equation N hN ζ
  let (j : SupersingularJ K p) : Finite (A j) :=
    Finite.of_equiv _ (autGroupEquivVerticalAut (representative j).equation)
  let (j : SupersingularJ K p) : Finite (L j) :=
    finiteOrientedLevel (representative j).equation N hN ζ hlevel hζ
  let (j : SupersingularJ K p) : MulAction (A j) (L j) := orientedAction _ _ _ _
  let e : SupersingularOrbits A L ≃ SupersingularPoints K p N hN ζ :=
    (Equiv.sigmaCongrRight fun j ↦
      fixedCurvePointsEquivOrbits (representative j).equation N hN ζ hlevel).trans
      (supersingularPointsEquivSigma K p N hN ζ hlevel)
  have he : automorphismMass A = ((p : ℚ) - 1) / 24 := by
    rw [← hmass]
    unfold automorphismMass eichlerMass
    exact Finset.sum_congr rfl fun j _ ↦ by
      change 1 / (Nat.card (A j) : ℚ) = 1 / (Nat.card (representative j).equation.autGroup : ℚ)
      rw [← Nat.card_congr (autGroupEquivVerticalAut (representative j).equation)]
  rw [← Nat.card_congr e]
  exact card_of_free_of_mass A L p (IgusaGonality.principalIndex N) he
    (fun j ↦ card_orientedLevel (representative j).equation N hN hlevel ζ hζ)
    (fun j ↦ eq_one_of_oriented_smul_eq_self (representative j).equation N hN ζ hlevel)

#print axioms card_supersingularPoints_of_eichler

end

section SmallCharacteristic

variable {K : Type u} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem subsingleton_j_of_one_model {p : ℕ} (s : SupersingularModel K p)
    (hs : ∀ t : SupersingularModel K p, t.equation.j = s.equation.j) :
    Subsingleton (SupersingularJ K p) :=
  ⟨fun j k ↦ Subtype.ext ((representative_j j).symm.trans
    ((hs _).trans ((hs _).symm.trans (representative_j k))))⟩

private theorem eichlerMass_of_one_model {p : ℕ} [Fintype (SupersingularJ K p)]
    (s : SupersingularModel K p)
    (hs : ∀ t : SupersingularModel K p, t.equation.j = s.equation.j) :
    eichlerMass K p = 1 / (Nat.card s.equation.autGroup : ℚ) := by
  classical
  let j : SupersingularJ K p := ⟨s.equation.j, ⟨s, rfl⟩⟩
  have := subsingleton_j_of_one_model s hs
  unfold eichlerMass automorphismMass
  rw [Finset.sum_eq_single j]
  · obtain ⟨C, hC⟩ := (representative j).equation.exists_variableChange_of_j_eq s.equation (hs _)
    have hcard := Nat.card_congr (MulAction.stabilizerEquivStabilizer hC.symm).toEquiv
    change Nat.card (representative j).equation.autGroup = Nat.card s.equation.autGroup at hcard
    rw [hcard]
  · intro j' _ hj'
    exact False.elim (hj' (Subsingleton.elim _ _))
  · simp

private def binaryModel (K : Type u) [Field K] [CharP K 2] : SupersingularModel K 2 :=
  ⟨binarySupersingular K, inferInstance, binarySupersingular_isSupersingular K⟩

omit [IsAlgClosed K] in
private theorem j_binary_eq [CharP K 2] (s : SupersingularModel K 2) :
    s.equation.j = (binaryModel K).equation.j :=
  (isSupersingular_iff_j_eq_zero_of_char_two.mp s.supersingular).trans
    (isSupersingular_iff_j_eq_zero_of_char_two.mp (binaryModel K).supersingular).symm

omit [IsAlgClosed K] in
private theorem charThree_two_ne_zero [CharP K 3] : (2 : K) ≠ 0 := by
  simpa only [Nat.cast_ofNat] using (not_congr (CharP.cast_eq_zero_iff K 3 2)).mpr (by decide)

local instance [CharP K 3] : NeZero (2 : K) := ⟨charThree_two_ne_zero⟩

private def ternaryModel (K : Type u) [Field K] [CharP K 3] : SupersingularModel K 3 :=
  ⟨ternarySupersingular K, inferInstanceAs (TauCeti.CurveX3SubX.curve K).IsElliptic,
    ternarySupersingular_isSupersingular K⟩

omit [IsAlgClosed K] in
private theorem j_ternary_eq [CharP K 3] (s : SupersingularModel K 3) :
    s.equation.j = (ternaryModel K).equation.j :=
  (isSupersingular_iff_j_eq_zero_of_char_three.mp s.supersingular).trans
    (isSupersingular_iff_j_eq_zero_of_char_three.mp (ternaryModel K).supersingular).symm

variable [DecidableEq K] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
variable (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)

include hlevel hζ in
/-- **Lemma 7.2 in characteristic two.** -/
theorem card_supersingularPoints_two [CharP K 2] :
    (Nat.card (SupersingularPoints K 2 N hN ζ) : ℚ) = IgusaGonality.principalIndex N / 12 := by
  have := subsingleton_j_of_one_model (binaryModel K) j_binary_eq
  let : Fintype (SupersingularJ K 2) := Fintype.ofFinite _
  have hmass := eichlerMass_of_one_model (binaryModel K) j_binary_eq
  change eichlerMass K 2 = 1 / (Nat.card (binarySupersingular K).autGroup : ℚ) at hmass
  rw [card_autGroup_binarySupersingular] at hmass
  have hmass' : eichlerMass K 2 = ((2 : ℚ) - 1) / 24 := hmass.trans (by norm_num)
  exact (card_supersingularPoints_of_eichler K 2 N hN ζ hlevel hζ hmass').trans (by
    simp only [Nat.cast_ofNat]
    ring)

include hlevel hζ in
/-- **Lemma 7.2 in characteristic three.** -/
theorem card_supersingularPoints_three [CharP K 3] :
    (Nat.card (SupersingularPoints K 3 N hN ζ) : ℚ) = IgusaGonality.principalIndex N / 6 := by
  have := subsingleton_j_of_one_model (ternaryModel K) j_ternary_eq
  let : Fintype (SupersingularJ K 3) := Fintype.ofFinite _
  have hmass := eichlerMass_of_one_model (ternaryModel K) j_ternary_eq
  change eichlerMass K 3 = 1 / (Nat.card (ternarySupersingular K).autGroup : ℚ) at hmass
  rw [card_autGroup_ternarySupersingular] at hmass
  have hmass' : eichlerMass K 3 = ((3 : ℚ) - 1) / 24 := hmass.trans (by norm_num)
  exact (card_supersingularPoints_of_eichler K 3 N hN ζ hlevel hζ hmass').trans (by
    simp only [Nat.cast_ofNat]
    ring)

#print axioms card_supersingularPoints_two
#print axioms card_supersingularPoints_three

end SmallCharacteristic

end IgusaPrincipalMass
