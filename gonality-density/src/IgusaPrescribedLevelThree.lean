import IgusaPrescribedSameCurve
import Mathlib.Data.Finite.Perm

/-! # The prescribed pairing in each geometric j-fibre at tame level three -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing Opposite
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaTameAction IgusaFullLevelUniversal
open IgusaTameComponents IgusaHesseComponent NajmanSupersingular Matrix IgusaMarkedTower
open scoped MatrixGroups

namespace IgusaPrescribedPairing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [IsAlgClosed K] (h3 : (3 : K) ≠ 0)

private abbrev Y := fullLevelScheme K 3
private abbrev S := Spec (CommRingCat.of (ParameterRing K))

variable {a : K} (ha : a ^ 2 + a + 1 = 0)

private def hesseHomeo : Y (K := K) ≃ₜ (S (K := K) ⊕ S (K := K)) :=
  (fullLevelIsoParameterLines h3 ha).hom.homeomorph.trans (coprodMk S S).symm

omit [IsAlgClosed K] in
private theorem hesseHomeo_left (t : S (K := K)) :
    hesseHomeo h3 ha (leftLine h3 ha t) = Sum.inl t := by
  let e := fullLevelIsoParameterLines h3 ha
  let i : S (K := K) ⟶ (S (K := K) ⨿ S (K := K)) := coprod.inl
  have H := congrArg (fun m : (S (K := K) ⨿ S (K := K)) ⟶ (S (K := K) ⨿ S (K := K)) =>
    m (i t)) e.inv_hom_id
  change e.hom (e.inv (i t)) = i t at H
  exact (congrArg (coprodMk S S).symm H).trans
    ((coprodMk S S).symm_apply_eq.mpr (coprodMk_inl S S t).symm)

omit [IsAlgClosed K] in
private theorem hesseHomeo_right (t : S (K := K)) :
    hesseHomeo h3 ha (rightLine h3 ha t) = Sum.inr t := by
  let e := fullLevelIsoParameterLines h3 ha
  let i : S (K := K) ⟶ (S (K := K) ⨿ S (K := K)) := coprod.inr
  have H := congrArg (fun m : (S (K := K) ⨿ S (K := K)) ⟶ (S (K := K) ⨿ S (K := K)) =>
    m (i t)) e.inv_hom_id
  change e.hom (e.inv (i t)) = i t at H
  exact (congrArg (coprodMk S S).symm H).trans
    ((coprodMk S S).symm_apply_eq.mpr (coprodMk_inr S S t).symm)

omit [IsAlgClosed K] in
private theorem mem_left_iff (x : Y (K := K)) :
    x ∈ Set.range (leftLine h3 ha) ↔ hesseHomeo h3 ha x ∈ Set.range Sum.inl := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (hesseHomeo_left h3 ha t).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (hesseHomeo h3 ha).injective ((hesseHomeo_left h3 ha t).trans ht)⟩

omit [IsAlgClosed K] in
private theorem mem_right_iff (x : Y (K := K)) :
    x ∈ Set.range (rightLine h3 ha) ↔ hesseHomeo h3 ha x ∈ Set.range Sum.inr := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, (hesseHomeo_right h3 ha t).symm⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, (hesseHomeo h3 ha).injective ((hesseHomeo_right h3 ha t).trans ht)⟩

omit [IsAlgClosed K] in
private theorem left_isClopen : IsClopen (Set.range (leftLine h3 ha)) := by
  have H := isClopen_range_inl (X := S (K := K)) (Y := S (K := K))
  have h : Set.range (leftLine h3 ha) = (hesseHomeo h3 ha) ⁻¹' Set.range Sum.inl :=
    Set.ext (mem_left_iff h3 ha)
  rw [h]
  exact H.preimage (hesseHomeo h3 ha).continuous

omit [IsAlgClosed K] in
private theorem right_isClopen : IsClopen (Set.range (rightLine h3 ha)) := by
  have H := isClopen_range_inr (X := S (K := K)) (Y := S (K := K))
  have h : Set.range (rightLine h3 ha) = (hesseHomeo h3 ha) ⁻¹' Set.range Sum.inr :=
    Set.ext (mem_right_iff h3 ha)
  rw [h]
  exact H.preimage (hesseHomeo h3 ha).continuous

omit [IsAlgClosed K] in
private theorem left_isComponent (t : S (K := K)) :
    connectedComponent (leftLine h3 ha t) = Set.range (leftLine h3 ha) := by
  apply le_antisymm ((left_isClopen h3 ha).connectedComponent_subset (Set.mem_range_self t))
  exact (isPreconnected_range (leftLine h3 ha).continuous).subset_connectedComponent (Set.mem_range_self t)

omit [IsAlgClosed K] in
private theorem right_isComponent (t : S (K := K)) :
    connectedComponent (rightLine h3 ha t) = Set.range (rightLine h3 ha) := by
  apply le_antisymm ((right_isClopen h3 ha).connectedComponent_subset (Set.mem_range_self t))
  exact (isPreconnected_range (rightLine h3 ha).continuous).subset_connectedComponent (Set.mem_range_self t)

omit [IsAlgClosed K] in
private theorem in_left_or_right (x : Y (K := K)) :
    x ∈ Set.range (leftLine h3 ha) ∨ x ∈ Set.range (rightLine h3 ha) := by
  rcases hs : hesseHomeo h3 ha x with t | t
  · exact Or.inl ((mem_left_iff h3 ha x).mpr ⟨t, hs.symm⟩)
  · exact Or.inr ((mem_right_iff h3 ha x).mpr ⟨t, hs.symm⟩)

omit [IsAlgClosed K] in
private theorem left_ne_right (t u : S (K := K)) :
    ConnectedComponents.mk (leftLine h3 ha t) ≠
      ConnectedComponents.mk (rightLine h3 ha u) := by
  intro h
  have H := ConnectedComponents.coe_eq_coe'.mp h.symm
  rw [left_isComponent] at H
  have := (mem_left_iff h3 ha _).mp H
  rw [hesseHomeo_right] at this
  obtain ⟨v, hv⟩ := this
  cases hv

omit [IsAlgClosed K] in
include h3 ha in
private theorem levelThree_cardComponents_aux :
    Nat.card (ConnectedComponents (Y (K := K))) = 2 := by
  let t : S (K := K) := genericPoint (S (K := K))
  let f (z : Bool) : ConnectedComponents (Y (K := K)) :=
    cond z (ConnectedComponents.mk (leftLine h3 ha t)) (ConnectedComponents.mk (rightLine h3 ha t))
  have hi : Function.Injective f := by
    intro z z' h
    cases z <;> cases z'
    · rfl
    · exact (left_ne_right h3 ha t t h.symm).elim
    · exact (left_ne_right h3 ha t t h).elim
    · rfl
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rcases in_left_or_right h3 ha x with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine ⟨true, (ConnectedComponents.coe_eq_coe'.mpr ?_).symm⟩
      rw [left_isComponent]
      exact Set.mem_range_self u
    · refine ⟨false, (ConnectedComponents.coe_eq_coe'.mpr ?_).symm⟩
      rw [right_isComponent]
      exact Set.mem_range_self u
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)

omit [IsAlgClosed K] in
include ha in
private theorem conjugate_changes_component_aux (x : Y (K := K)) :
    ConnectedComponents.mk (conjugateFullLevel h3 x) ≠ ConnectedComponents.mk x := by
  rcases in_left_or_right h3 ha x with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have H := congrArg (fun m : S ⟶ Y => m t) (leftLine_conjugateFullLevel h3 ha)
    change conjugateFullLevel h3 (leftLine h3 ha t) = rightLine h3 ha t at H
    exact H ▸ (left_ne_right h3 ha t t).symm
  · have H := congrArg (fun m : S ⟶ Y => m t) (rightLine_conjugateFullLevel h3 ha)
    change conjugateFullLevel h3 (rightLine h3 ha t) = leftLine h3 ha t at H
    exact H ▸ left_ne_right h3 ha t t

include h3 in
/-- The two Hesse summands are the two geometric full-level components. -/
theorem levelThree_cardComponents : Nat.card (ConnectedComponents (Y (K := K))) = 2 := by
  obtain ⟨_, ha⟩ := existsHesseRoot (K := K)
  exact levelThree_cardComponents_aux h3 ha

/-- Conjugating a level-three marking exchanges the two Hesse components. -/
theorem conjugate_changes_component (x : Y (K := K)) :
    ConnectedComponents.mk (conjugateFullLevel h3 x) ≠ ConnectedComponents.mk x := by
  obtain ⟨_, ha⟩ := existsHesseRoot (K := K)
  exact conjugate_changes_component_aux h3 ha x

set_option backward.isDefEq.respectTransparency true

private theorem eq_one_of_cube_eq_one_of_card_two {P : Type} [Group P]
    (hP : Nat.card P = 2) {x : P} (hx : x ^ 3 = 1) : x = 1 := by
  have h₂ : orderOf x ∣ 2 := hP ▸ orderOf_dvd_natCard x
  have h₃ : orderOf x ∣ 3 := orderOf_dvd_of_pow_eq_one hx
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd h₂ h₃))

/-- Determinant-one change of marking fixes each Hesse component. -/
theorem componentAction_sl_three (g : SL(2, ZMod 3)) :
    componentAction (K := K) (N := 3) h3 (by decide : 3 ≤ 3) (SpecialLinearGroup.toGL g) = 1 := by
  let C := (Equiv.Perm (ConnectedComponents (Y (K := K))))ᵐᵒᵖ
  let a : SL(2, ZMod 3) →* C := (componentAction (K := K) (N := 3) h3 (by decide : 3 ≤ 3)).comp SpecialLinearGroup.toGL
  let : Finite (ConnectedComponents (Y (K := K))) :=
    Nat.finite_of_card_ne_zero (by rw [levelThree_cardComponents h3]; decide)
  have hC : Nat.card C = 2 := by
    rw [show Nat.card C = Nat.card (Equiv.Perm (ConnectedComponents (Y (K := K)))) from
      Nat.card_congr MulOpposite.opEquiv.symm, Nat.card_perm, levelThree_cardComponents h3]
    decide
  have hsub : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct (Fin 2) (ZMod 3) → SL(2, ZMod 3))) ≤ a.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, r⟩, rfl⟩
    change a (SpecialLinearGroup.transvection hij r) = 1
    let u := SpecialLinearGroup.transvection hij r
    have hu : u ^ 3 = 1 := by
      change SpecialLinearGroup.transvection hij r ^ 3 = 1
      have hz : (3 : ℕ) • r = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
      rw [SpecialLinearGroup.transvection_pow, hz]
      ext i' j'
      simp
    have hpow : a u ^ 3 = 1 := by rw [← map_pow, hu, map_one]
    exact eq_one_of_cube_eq_one_of_card_two (P := C) hC hpow
  rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field] at hsub
  exact hsub (Subgroup.mem_top g)

private abbrev markType (W : WeierstrassCurve K) [W.IsElliptic] :=
  (ModuliProblem.gamma (Spec (.of K)) 3).obj (op (weierstrassEllObj W))

private abbrev pointOf (W : WeierstrassCurve K) [W.IsElliptic] (α : markType W) : Y (K := K) :=
  classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K)

private abbrev changeThree (W : WeierstrassCurve K) [W.IsElliptic]
    (g : GL (Fin 2) (ZMod 3)) (α : markType W) : markType W :=
  changeMark (E := weierstrassEllObj W) g α

omit [IsAlgClosed K] in
private theorem componentAction_changeMark_three (W : WeierstrassCurve K) [W.IsElliptic]
    (α : markType W) (g : GL (Fin 2) (ZMod 3)) :
    (componentAction (K := K) (N := 3) h3 (by decide : 3 ≤ 3) g).unop (ConnectedComponents.mk (pointOf W α)) =
      ConnectedComponents.mk (pointOf W (changeThree W g α)) := by
  rw [componentAction_apply (K := K) (N := 3)]
  exact (congrArg (fun z : Spec (.of K) ⟶ fullLevelScheme K 3 =>
    ConnectedComponents.mk (z (closedPoint K)))
    (classify_changeMark (K := K) (N := 3) (E := weierstrassEllObj W) h3
      (by decide : 3 ≤ 3) g α)).symm

include h3 in
private theorem exists_changeMark_three (W : WeierstrassCurve K) [W.IsElliptic]
    (α β : markType W) : ∃ g : GL (Fin 2) (ZMod 3), changeThree W g α = β := by
  let e := fullLevelEquivBasis W 3 h3
  obtain ⟨g, hg⟩ := (basisMatrixEquiv (e α)).surjective (e β)
  exact ⟨g, e.injective ((basis_changeMark W h3 g α).trans hg)⟩

include h3 in
/-- On each fixed elliptic curve over the algebraically closed ground field at
tame level three, the field-level Weil pairing distinguishes the two Hesse
components. -/
theorem fullLevelWeilPairing_eq_iff_component_same_curve_three
    (W : WeierstrassCurve K) [W.IsElliptic] (α β : markType W) :
    fullLevelWeilPairing W 3 h3 α = fullLevelWeilPairing W 3 h3 β ↔
      ConnectedComponents.mk (pointOf W α) = ConnectedComponents.mk (pointOf W β) := by
  let act := componentAction (K := K) (N := 3) h3 (by decide : 3 ≤ 3)
  let ca := ConnectedComponents.mk (pointOf W α)
  let a := pointOf W α
  have diag (g : GL (Fin 2) (ZMod 3)) : act g = act (secondDiagonal 3 (GeneralLinearGroup.det g)) :=
    componentAction_eq_diagonal_of_sl (K := K) (N := 3) h3 (by decide) (componentAction_sl_three h3) g
  have trivial (g : GL (Fin 2) (ZMod 3)) (hg : GeneralLinearGroup.det g = 1) : act g = 1 := by
    rw [diag g, hg, map_one, map_one]
  obtain ⟨γ, hγ⟩ := classify_conjugateFullLevel (X := weierstrassEllObj W) h3 α
  obtain ⟨g₀, hg₀⟩ := exists_changeMark_three h3 W α γ
  have hγ' : pointOf W γ = conjugateFullLevel h3 a :=
    congrArg (fun z : Spec (.of K) ⟶ fullLevelScheme K 3 => z (closedPoint K)) hγ
  have hmove : (act g₀).unop ca ≠ ca := by
    have H := componentAction_changeMark_three h3 W α g₀
    rw [hg₀, hγ'] at H
    exact fun h => conjugate_changes_component h3 a (H.symm.trans h)
  have hd₀ : GeneralLinearGroup.det g₀ ≠ 1 := fun hd => hmove (by rw [trivial g₀ hd]; rfl)
  obtain ⟨g, hg⟩ := exists_changeMark_three h3 W α β
  have hb : (act g).unop ca = ConnectedComponents.mk (pointOf W β) := by
    simpa only [hg] using componentAction_changeMark_three h3 W α g
  have hp := fullLevelWeilPairing_changeMark_eq_iff_det_one (N := 3) h3 W α g
  change fullLevelWeilPairing W 3 h3 (changeThree W g α) = _ ↔ _ at hp
  rw [hg] at hp
  refine eq_comm.trans (hp.trans ⟨fun h => ?_, fun h => ?_⟩)
  · have H : (act g).unop ca = ca := by rw [trivial g h]; rfl
    exact H.symm.trans hb
  · by_contra hd
    have hu : ∀ u v : (ZMod 3)ˣ, u ≠ 1 → v ≠ 1 → u = v := by decide
    have E := hu _ _ hd hd₀
    have H := (diag g).trans ((congrArg (fun u => act (secondDiagonal 3 u)) E).trans (diag g₀).symm)
    exact hmove ((congrArg (fun A => A.unop ca) H).symm.trans (hb.trans h.symm))

/-- The level-three comparison on a single j-fibre is independent of the
equations used to present its marked elliptic curves. -/
theorem fullLevelWeilPairing_eq_iff_component_of_j_eq_three
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] (hj : W.j = V.j)
    (α : markType W) (β : markType V) :
    fullLevelWeilPairing W 3 h3 α = fullLevelWeilPairing V 3 h3 β ↔
      ConnectedComponents.mk (pointOf W α) = ConnectedComponents.mk (pointOf V β) := by
  obtain ⟨f, hf⟩ := exists_modelHom_of_j_eq hj
  let β' : markType W := (ModuliProblem.gamma (Spec (.of K)) 3).map f.op β
  have he : fullLevelWeilPairing W 3 h3 β' = fullLevelWeilPairing V 3 h3 β :=
    fullLevelWeilPairing_map f hf 3 h3 β
  have hc : pointOf W β' = pointOf V β := by
    have H := (classifyFullLevel_map f β).trans
      ((congrArg (· ≫ classifyFullLevel (X := weierstrassEllObj V) β) hf).trans
        (Category.id_comp _))
    exact congrArg (fun z : Spec (.of K) ⟶ fullLevelScheme K 3 => z (closedPoint K)) H
  have H := fullLevelWeilPairing_eq_iff_component_same_curve_three h3 W α β'
  rwa [he, hc] at H

variable {p N : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]

/-- At every tame level, a single supersingular j-invariant implies that the
prescribed supersingular pairing fibre lies on the component through a marking
of that pairing. -/
theorem containsPairingPoints_of_unique_supersingular_j_all_tame (T : Mark K p N)
    (hj : ∀ s : SupersingularModel K p, s.equation.j = T.model.equation.j)
    (ζ : Additive (rootsOfUnity N K))
    (hζ : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ) :
    T.ContainsPairingPoints ζ := by
  by_cases hn : 4 ≤ N
  · exact containsPairingPoints_of_unique_supersingular_j hn T hj ζ hζ
  have he : N = 3 := by have := T.fine; omega
  subst N
  intro a
  obtain ⟨s, β, hb⟩ := a.property
  have H := (fullLevelWeilPairing_eq_iff_component_of_j_eq_three T.tame
    s.equation T.model.equation (hj s) β.val T.marking).mp
    (β.property.trans hζ.symm)
  rw [← SetLike.mem_coe, componentOpen_coe, ← hb]
  exact ConnectedComponents.coe_eq_coe'.mp H

include p in
/-- Over any fixed geometric j-fibre at any tame level, equality of Weil pairings
is equivalent to equality of connected components. -/
theorem fullLevelWeilPairing_eq_iff_component_of_j_eq_all_tame
    (hN : (N : K) ≠ 0) (hlevel : 3 ≤ N)
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] (hj : W.j = V.j)
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W)))
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj V))) :
    fullLevelWeilPairing W N hN α = fullLevelWeilPairing V N hN β ↔
      ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K)) =
        ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj V) β (closedPoint K)) := by
  by_cases hn : 4 ≤ N
  · exact fullLevelWeilPairing_eq_iff_component_of_j_eq (p := p) hN hn W V hj α β
  have he : N = 3 := by omega
  subst N
  exact fullLevelWeilPairing_eq_iff_component_of_j_eq_three hN W V hj α β

#print axioms levelThree_cardComponents
#print axioms componentAction_sl_three
#print axioms fullLevelWeilPairing_eq_iff_component_same_curve_three
#print axioms fullLevelWeilPairing_eq_iff_component_of_j_eq_three
#print axioms containsPairingPoints_of_unique_supersingular_j_all_tame
#print axioms fullLevelWeilPairing_eq_iff_component_of_j_eq_all_tame

end
end IgusaPrescribedPairing
