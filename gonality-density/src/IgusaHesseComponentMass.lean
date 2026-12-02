import IgusaHesseComponent
import IgusaLevelThreeBinary

/-! # The supersingular mass on a tame level-three component -/

open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny
open IgusaPrincipalMass IgusaFullLevelUniversal NajmanSupersingular

namespace IgusaHesseComponent
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

private abbrev ModelObj (W : WeierstrassCurve K) [W.IsElliptic] : EllObj (Spec (.of K)) :=
  weierstrassEllObj W

private abbrev FullLevel (W : WeierstrassCurve K) [W.IsElliptic] :=
  (ModuliProblem.gamma (Spec (.of K)) 3).obj (op (ModelObj W))

variable (p : ℕ) [Fact p.Prime] [CharP K p] (h3 : (3 : K) ≠ 0)

/-- Supersingular geometric points of the full level-three moduli scheme. -/
abbrev SupersingularFullLevelPoints :=
  {y : Spec (.of K) ⟶ fullLevelScheme K 3 //
    ∃ (s : SupersingularModel K p) (α : FullLevel s.equation), classifyFullLevel α = y}

/-- Supersingular geometric points whose images belong to a specified connected component. -/
abbrev SupersingularComponentPoints (x : fullLevelScheme K 3) :=
  {y : SupersingularFullLevelPoints (K := K) p //
    y.val (closedPoint K) ∈ connectedComponent x}

private theorem full_pairing_ne_zero {W : WeierstrassCurve K} [W.IsElliptic]
    (α : FullLevel W) : fullLevelWeilPairing W 3 h3 α ≠ 0 := by
  let b := fullLevelEquivBasis W 3 h3 α
  intro h
  have H := (isAlt_weilPairingBilin W 3 h3).eq_zero_of_smul_apply_basis_eq_zero b
    (separatingLeft_weilPairingBilin W 3 h3) (r := (1 : ZMod 3))
    (show (1 : ZMod 3) • fullLevelWeilPairing W 3 h3 α = 0 by rw [h, smul_zero])
  exact one_ne_zero H

private theorem zmod_three_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = -1 := by
  revert i
  decide

variable {p h3}

omit [IsAlgClosed K] in
private theorem primitiveCoordinates {ζ : Additive (rootsOfUnity 3 K)}
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) 3) :
    hζ.zmodEquivRootsOfUnity 1 = ζ := by
  apply Additive.toMul.injective
  apply Subtype.ext
  simpa using hζ.coe_zmodEquivRootsOfUnity_apply_natCast 1

omit [IsAlgClosed K] in
private theorem primitive_ne_neg {ζ : Additive (rootsOfUnity 3 K)}
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) 3) : ζ ≠ -ζ := by
  intro h
  have h' : hζ.zmodEquivRootsOfUnity 1 = hζ.zmodEquivRootsOfUnity (-1) := by
    rw [map_neg, primitiveCoordinates hζ]
    exact h
  exact (by decide : (1 : ZMod 3) ≠ -1) (hζ.zmodEquivRootsOfUnity.injective h')

omit [IsAlgClosed K] in
private theorem eq_primitive_or_neg {ζ : Additive (rootsOfUnity 3 K)}
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) 3) {η : Additive (rootsOfUnity 3 K)}
    (hη : η ≠ 0) : η = ζ ∨ η = -ζ := by
  obtain ⟨i, rfl⟩ := hζ.zmodEquivRootsOfUnity.surjective η
  rcases zmod_three_cases i with rfl | rfl | rfl
  · exact (hη (map_zero _)).elim
  · exact Or.inl (primitiveCoordinates hζ)
  · exact Or.inr (by rw [map_neg, primitiveCoordinates hζ])

private def forgetPairing {ζ : Additive (rootsOfUnity 3 K)}
    (y : SupersingularPoints K p 3 h3 ζ) : SupersingularFullLevelPoints (K := K) p :=
  ⟨y.val, by
    obtain ⟨s, α, hα⟩ := y.property
    exact ⟨s, α.val, hα⟩⟩

omit [Fact p.Prime] [CharP K p] in
private theorem forgetPairing_injective {ζ : Additive (rootsOfUnity 3 K)} :
    Function.Injective (forgetPairing (p := p) (h3 := h3) (ζ := ζ)) :=
  fun _ _ h => Subtype.ext (congrArg (fun y : SupersingularFullLevelPoints (K := K) p => y.val) h)

private theorem pairing_eq_of_classifying_eq (h3 : (3 : K) ≠ 0)
    {U V : WeierstrassCurve K} [U.IsElliptic] [V.IsElliptic]
    (α : FullLevel U) (β : FullLevel V)
    (h : classifyFullLevel α = classifyFullLevel β) :
    fullLevelWeilPairing U 3 h3 α = fullLevelWeilPairing V 3 h3 β := by
  obtain ⟨f, hf, he⟩ :=
    (classifyFullLevel_eq_iff (N := 3) h3 (le_refl 3) rfl rfl α β (𝟙 _)).mp
      (h.trans (Category.id_comp _).symm)
  exact (congrArg (fullLevelWeilPairing U 3 h3) he).symm.trans
    (fullLevelWeilPairing_map f hf 3 h3 β)

omit [Fact p.Prime] [CharP K p] in
private theorem distinct_pairing_points {ζ η : Additive (rootsOfUnity 3 K)}
    (hne : ζ ≠ η) (y : SupersingularPoints K p 3 h3 ζ) (z : SupersingularPoints K p 3 h3 η) :
    forgetPairing y ≠ forgetPairing z := by
  intro h
  have hyz : y.val = z.val :=
    congrArg (fun t : SupersingularFullLevelPoints (K := K) p => t.val) h
  obtain ⟨s, α, hα⟩ := y.property
  obtain ⟨t, β, hβ⟩ := z.property
  exact hne (α.property.symm.trans
    ((pairing_eq_of_classifying_eq h3 α.val β.val (hα.trans (hyz.trans hβ.symm))).trans β.property))

private def pairingSumEquiv {ζ : Additive (rootsOfUnity 3 K)}
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) 3) :
    (SupersingularPoints K p 3 h3 ζ ⊕ SupersingularPoints K p 3 h3 (-ζ)) ≃
      SupersingularFullLevelPoints (K := K) p :=
  Equiv.ofBijective (Sum.elim forgetPairing forgetPairing) ⟨by
    rintro (y | y) (z | z) h
    · exact congrArg Sum.inl (forgetPairing_injective h)
    · exact (distinct_pairing_points (primitive_ne_neg hζ) y z h).elim
    · exact (distinct_pairing_points (primitive_ne_neg hζ) z y h.symm).elim
    · exact congrArg Sum.inr (forgetPairing_injective h), by
    intro y
    obtain ⟨s, α, hα⟩ := y.property
    rcases eq_primitive_or_neg hζ (full_pairing_ne_zero h3 α) with h | h
    · exact ⟨Sum.inl ⟨y.val, s, ⟨α, h⟩, hα⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨y.val, s, ⟨α, h⟩, hα⟩, Subtype.ext rfl⟩⟩

/-- The full moduli scheme has twice the fixed-pairing supersingular mass at level three. -/
theorem card_supersingularFullLevelPoints (h3 : (3 : K) ≠ 0) :
    Nat.card (SupersingularFullLevelPoints (K := K) p) = 2 * (p - 1) := by
  let : NeZero (3 : K) := ⟨h3⟩
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  let ζ := Additive.ofMul hu.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) 3 := IsPrimitiveRoot.coe_units_iff.mp (by
    change IsPrimitiveRoot (((hu.toRootsOfUnity : rootsOfUnity 3 K) : Kˣ) : K) 3
    rwa [hu.val_toRootsOfUnity_coe])
  have hζ' : IsPrimitiveRoot ((-ζ).toMul : Kˣ) 3 := hζ.inv
  have hp : p.Prime := Fact.out
  have h₁ := card_supersingularPoints_nat hp (le_refl 3) h3 ζ hζ
  have h₂ := card_supersingularPoints_nat hp (le_refl 3) h3 (-ζ) hζ'
  rw [IgusaLevelThreeBinary.principalIndex_three, Nat.mul_div_cancel _ (by decide)] at h₁ h₂
  have : Finite (SupersingularPoints K p 3 h3 ζ) :=
    Nat.finite_of_card_ne_zero (h₁.trans_ne (by have := hp.two_le; omega))
  have : Finite (SupersingularPoints K p 3 h3 (-ζ)) :=
    Nat.finite_of_card_ne_zero (h₂.trans_ne (by have := hp.two_le; omega))
  rw [← Nat.card_congr (pairingSumEquiv (p := p) (h3 := h3) hζ), Nat.card_sum, h₁, h₂]
  omega

private def conjugateSupersingular (h3 : (3 : K) ≠ 0) :
    SupersingularFullLevelPoints (K := K) p ≃ SupersingularFullLevelPoints (K := K) p := by
  let f (y : SupersingularFullLevelPoints (K := K) p) :
      SupersingularFullLevelPoints (K := K) p :=
    ⟨y.val ≫ conjugateFullLevel h3, by
      obtain ⟨s, α, hα⟩ := y.property
      obtain ⟨β, hβ⟩ := classify_conjugateFullLevel h3 α
      exact ⟨s, β, hβ.trans (congrArg (· ≫ conjugateFullLevel h3) hα)⟩⟩
  refine ⟨f, f, ?_, ?_⟩ <;> intro y <;> apply Subtype.ext <;>
    exact (Category.assoc _ _ _).trans ((congrArg (y.val ≫ ·)
      (conjugateFullLevel_involutive h3)).trans (Category.comp_id _))

section Branches

variable (h3 : (3 : K) ≠ 0) {a : K} (ha : a ^ 2 + a + 1 = 0)

private abbrev Line := Spec (.of (ParameterRing K))
private abbrev L := leftLine h3 ha
private abbrev R := rightLine h3 ha

omit [IsAlgClosed K] in
private theorem left_or_right (x : fullLevelScheme K 3) :
    x ∈ Set.range (L h3 ha) ∨ x ∈ Set.range (R h3 ha) := by
  let e := fullLevelIsoParameterLines h3 ha
  have inv_hom (y : fullLevelScheme K 3) : e.inv (e.hom y) = y := by
    rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  obtain ⟨y | y, hy⟩ := (coprodMk (Line (K := K)) (Line (K := K))).surjective (e.hom x)
  · rw [coprodMk_inl] at hy
    exact Or.inl ⟨y, (congrArg e.inv hy).trans (inv_hom x)⟩
  · rw [coprodMk_inr] at hy
    exact Or.inr ⟨y, (congrArg e.inv hy).trans (inv_hom x)⟩

omit [IsAlgClosed K] in
private theorem not_left_and_right {x : fullLevelScheme K 3}
    (hl : x ∈ Set.range (L h3 ha)) (hr : x ∈ Set.range (R h3 ha)) : False := by
  let e := fullLevelIsoParameterLines h3 ha
  obtain ⟨l, hl'⟩ := hl
  obtain ⟨r, hr'⟩ := hr
  let S := Line (K := K)
  let li : S ⟶ S ⨿ S := coprod.inl
  let ri : S ⟶ S ⨿ S := coprod.inr
  have h : e.inv (li l) = e.inv (ri r) := hl'.trans hr'.symm
  have hi : Function.Injective (fun y : (S ⨿ S : Scheme) => e.inv y) := e.inv.homeomorph.injective
  exact inl_ne_inr S S l r (hi h)

private abbrev OnLine (f : Line (K := K) ⟶ fullLevelScheme K 3) :=
  {y : SupersingularFullLevelPoints (K := K) p //
    y.val (closedPoint K) ∈ Set.range f}

omit [IsAlgClosed K] in
private theorem conjugate_mem_right {y : fullLevelScheme K 3} (hy : y ∈ Set.range (L h3 ha)) :
    conjugateFullLevel h3 y ∈ Set.range (R h3 ha) := by
  obtain ⟨w, hw⟩ := hy
  have h := congrArg (fun q : Line (K := K) ⟶ fullLevelScheme K 3 => q w)
    (leftLine_conjugateFullLevel h3 ha)
  rw [Scheme.Hom.comp_apply] at h
  exact ⟨w, h.symm.trans (congrArg (conjugateFullLevel h3) hw)⟩

omit [IsAlgClosed K] in
private theorem conjugate_mem_left {y : fullLevelScheme K 3} (hy : y ∈ Set.range (R h3 ha)) :
    conjugateFullLevel h3 y ∈ Set.range (L h3 ha) := by
  obtain ⟨w, hw⟩ := hy
  have h := congrArg (fun q : Line (K := K) ⟶ fullLevelScheme K 3 => q w)
    (rightLine_conjugateFullLevel h3 ha)
  rw [Scheme.Hom.comp_apply] at h
  exact ⟨w, h.symm.trans (congrArg (conjugateFullLevel h3) hw)⟩

private def conjugationBetweenLines : OnLine (p := p) (L h3 ha) ≃ OnLine (p := p) (R h3 ha) :=
  (conjugateSupersingular (p := p) h3).subtypeEquiv fun y => by
    let z : Spec (.of K) := closedPoint K
    change y.val z ∈ Set.range (L h3 ha) ↔
      (y.val ≫ conjugateFullLevel h3) z ∈ Set.range (R h3 ha)
    rw [Scheme.Hom.comp_apply y.val (conjugateFullLevel h3) z]
    refine ⟨conjugate_mem_right h3 ha, fun ht => ?_⟩
    have H := conjugate_mem_left h3 ha ht
    have h_inv : conjugateFullLevel h3 (conjugateFullLevel h3 (y.val z)) = y.val z := by
      rw [← Scheme.Hom.comp_apply, conjugateFullLevel_involutive]
      rfl
    exact h_inv ▸ H

private def splitSupersingular :
    (OnLine (p := p) (L h3 ha) ⊕ OnLine (p := p) (R h3 ha)) ≃
      SupersingularFullLevelPoints (K := K) p :=
  Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ⟨by
    rintro (y | y) (z | z) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h' : y.val = z.val := h
      exact (not_left_and_right h3 ha y.property (h' ▸ z.property)).elim
    · have h' : z.val = y.val := h.symm
      exact (not_left_and_right h3 ha z.property (h' ▸ y.property)).elim
    · exact congrArg Sum.inr (Subtype.ext h), by
    intro y
    rcases left_or_right h3 ha (y.val (closedPoint K)) with h | h
    · exact ⟨.inl ⟨y, h⟩, rfl⟩
    · exact ⟨.inr ⟨y, h⟩, rfl⟩⟩

private theorem card_onLines :
    Nat.card (OnLine (p := p) (L h3 ha)) = p - 1 ∧
    Nat.card (OnLine (p := p) (R h3 ha)) = p - 1 := by
  have H := card_supersingularFullLevelPoints (p := p) h3
  have : Finite (SupersingularFullLevelPoints (K := K) p) :=
    Nat.finite_of_card_ne_zero (H.trans_ne (by have := (Fact.out : p.Prime).two_le; omega))
  have : Finite (OnLine (p := p) (L h3 ha)) := Finite.of_injective _ Subtype.val_injective
  have : Finite (OnLine (p := p) (R h3 ha)) := Finite.of_injective _ Subtype.val_injective
  have Hsum := Nat.card_congr (splitSupersingular (p := p) h3 ha)
  have Heq := Nat.card_congr (conjugationBetweenLines (p := p) h3 ha)
  rw [Nat.card_sum, H] at Hsum
  omega

omit [IsAlgClosed K] in
private theorem component_eq_range_of_mem (x : fullLevelScheme K 3)
    {f g : Line (K := K) ⟶ fullLevelScheme K 3} [IsOpenImmersion f] [IsOpenImmersion g]
    (hd : ∀ {y}, y ∈ Set.range f → y ∈ Set.range g → False)
    (hu : ∀ y, y ∈ Set.range f ∨ y ∈ Set.range g) (hx : x ∈ Set.range f) :
    connectedComponent x = Set.range f := by
  have hc : (Set.range f)ᶜ = Set.range g := by
    ext y
    change (y ∉ Set.range f) ↔ y ∈ Set.range g
    exact ⟨(hu y).resolve_left, fun hy hf => hd hf hy⟩
  have hclopen : IsClopen (Set.range f) :=
    ⟨isOpen_compl_iff.mp (hc.symm ▸ g.isOpenEmbedding.isOpen_range),
      f.isOpenEmbedding.isOpen_range⟩
  have : IsIntegral (Line (K := K)) := inferInstanceAs (IsIntegral (Spec (.of (ParameterRing K))))
  exact (hclopen.connectedComponent_subset hx).antisymm
    ((isPreconnected_range f.continuous).subset_connectedComponent hx)


include h3 ha in
/-- The two Hesse summands give the two connected components. -/
def connectedComponentsEquivBool_of_root :
    ConnectedComponents (fullLevelScheme K 3) ≃ Bool := by
  let S := Line (K := K)
  have : IsIntegral S := inferInstanceAs (IsIntegral (Spec (.of (ParameterRing K))))
  let w : S := Classical.choice (IsIntegral.nonempty (X := S))
  let l := L h3 ha
  let r := R h3 ha
  have hwL : l w ∈ Set.range l := ⟨w, rfl⟩
  have hwR : r w ∈ Set.range r := ⟨w, rfl⟩
  have hl := component_eq_range_of_mem (l w) (f := l) (g := r)
    (not_left_and_right h3 ha) (left_or_right h3 ha) hwL
  have hr := component_eq_range_of_mem (r w) (f := r) (g := l)
    (fun hx hy => not_left_and_right h3 ha hy hx) (fun y => (left_or_right h3 ha y).symm) hwR
  have hne : ConnectedComponents.mk (l w) ≠ ConnectedComponents.mk (r w) := by
    intro h
    exact not_left_and_right h3 ha hwL (hr ▸ (ConnectedComponents.coe_eq_coe'.mp h))
  let f (b : Bool) : ConnectedComponents (fullLevelScheme K 3) :=
    if b then ConnectedComponents.mk (r w) else ConnectedComponents.mk (l w)
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro b b' h
    cases b <;> cases b'
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases left_or_right h3 ha y with hy | hy
    · exact ⟨false, (ConnectedComponents.coe_eq_coe'.mpr (hl.symm ▸ hy)).symm⟩
    · exact ⟨true, (ConnectedComponents.coe_eq_coe'.mpr (hr.symm ▸ hy)).symm⟩

include h3 ha in
/-- Every Hesse component carries the full numerical supersingular mass p − 1. -/
theorem card_supersingularComponentPoints_of_root (x : fullLevelScheme K 3) :
    Nat.card (SupersingularComponentPoints (p := p) x) = p - 1 := by
  rcases left_or_right h3 ha x with hx | hx
  · have H := component_eq_range_of_mem x (f := L h3 ha) (g := R h3 ha)
      (not_left_and_right h3 ha) (left_or_right h3 ha) hx
    have E : SupersingularComponentPoints (p := p) x ≃ OnLine (p := p) (L h3 ha) :=
      Equiv.subtypeEquivRight fun y => by rw [H]
    exact (Nat.card_congr E).trans (card_onLines (p := p) h3 ha).1
  · have H := component_eq_range_of_mem x (f := R h3 ha) (g := L h3 ha)
      (fun hr hl => not_left_and_right h3 ha hl hr) (fun y => (left_or_right h3 ha y).symm) hx
    have E : SupersingularComponentPoints (p := p) x ≃ OnLine (p := p) (R h3 ha) :=
      Equiv.subtypeEquivRight fun y => by rw [H]
    exact (Nat.card_congr E).trans (card_onLines (p := p) h3 ha).2

end Branches

/-- Each connected component of the full level-three moduli scheme over an algebraically
closed field of characteristic different from three contains p − 1 supersingular points. -/
theorem card_supersingularComponentPoints (h3 : (3 : K) ≠ 0) (x : fullLevelScheme K 3) :
    Nat.card (SupersingularComponentPoints (p := p) x) = p - 1 := by
  obtain ⟨a, ha⟩ := existsHesseRoot (K := K)
  exact card_supersingularComponentPoints_of_root (h3 := h3) ha x

/-- The full level-three moduli scheme has exactly two connected components. -/
def connectedComponentsEquivBool (h3 : (3 : K) ≠ 0) :
    ConnectedComponents (fullLevelScheme K 3) ≃ Bool :=
  connectedComponentsEquivBool_of_root (h3 := h3) (existsHesseRoot (K := K)).choose_spec

theorem card_connectedComponents (h3 : (3 : K) ≠ 0) :
    Nat.card (ConnectedComponents (fullLevelScheme K 3)) = 2 := by
  rw [Nat.card_congr (connectedComponentsEquivBool h3), Nat.card_eq_fintype_card,
    Fintype.card_bool]


/-- The topological centers of the supersingular geometric points on one full level-three component. -/
abbrev SupersingularCenters (x : fullLevelScheme K 3) :=
  {y : fullLevelScheme K 3 // y ∈ connectedComponent x ∧
    ∃ (s : SupersingularModel K p) (α : FullLevel s.equation),
      classifyFullLevel α (closedPoint K) = y}

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem supersingularFullLevelPoint_over (h3 : (3 : K) ≠ 0)
    (y : SupersingularFullLevelPoints (K := K) p) :
    y.val ≫ (fullLevelSchemeOver K 3 h3 (le_refl 3)).hom = 𝟙 _ := by
  obtain ⟨s, α, hα⟩ := y.property
  have h := classifyFullLevel_comp_structure (K := K) (N := 3) h3 (le_refl 3)
    (X := ModelObj s.equation) α
  exact (congrArg (· ≫ (fullLevelSchemeOver K 3 h3 (le_refl 3)).hom) hα.symm).trans h

omit [IsAlgClosed K] [Fact p.Prime] [CharP K p] in
private theorem supersingularFullLevelPoint_injective (h3 : (3 : K) ≠ 0) :
    Function.Injective (fun y : SupersingularFullLevelPoints (K := K) p => y.val (closedPoint K)) := by
  intro a b h
  apply Subtype.ext
  have H := (comp_eq_comp_iff_of_section (supersingularFullLevelPoint_over h3 a)
    (supersingularFullLevelPoint_over h3 b) (𝟙 _) (closedPoint K)).mpr h
  simpa only [Category.id_comp] using H

/-- Distinct level-three supersingular field points on a component have distinct centers. -/
def supersingularCentersEquiv (h3 : (3 : K) ≠ 0) (x : fullLevelScheme K 3) :
    SupersingularComponentPoints (p := p) x ≃ SupersingularCenters (p := p) x :=
  Equiv.ofBijective (fun y => ⟨y.val.val (closedPoint K), y.property, by
    obtain ⟨s, α, hα⟩ := y.val.property
    exact ⟨s, α, congrArg (fun z : Spec (.of K) ⟶ fullLevelScheme K 3 => z (closedPoint K)) hα⟩⟩)
    ⟨fun _ _ h => Subtype.ext (supersingularFullLevelPoint_injective h3 (congrArg Subtype.val h)), by
      intro y
      obtain ⟨s, α, hα⟩ := y.property.2
      refine ⟨⟨⟨classifyFullLevel α, s, α, rfl⟩, hα.symm ▸ y.property.1⟩, Subtype.ext hα⟩⟩

/-- The precise number of supersingular centers on the selected component at tame level three. -/
theorem card_supersingularCenters (h3 : (3 : K) ≠ 0) (x : fullLevelScheme K 3) :
    Nat.card (SupersingularCenters (p := p) x) = p - 1 :=
  (Nat.card_congr (supersingularCentersEquiv h3 x)).symm.trans
    (card_supersingularComponentPoints h3 x)

#print axioms card_supersingularFullLevelPoints
#print axioms card_supersingularComponentPoints
#print axioms card_supersingularCenters
#print axioms connectedComponentsEquivBool


end
end IgusaHesseComponent
