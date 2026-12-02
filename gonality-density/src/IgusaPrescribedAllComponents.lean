import IgusaPrescribedGlobal
import IgusaPrescribedLevelThree
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Prescribed Weil values on all fine components, including the Hesse level -/
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry IgusaFullLevelUniversal IgusaPrincipalMass
open IgusaTameAction IgusaTameComponents IgusaMarkedTower NajmanSupersingular
open ModuliProblem
namespace IgusaPrescribedPairing
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} [NeZero N] (hn : (N : K) ≠ 0) (h3 : 3 ≤ N)
private abbrev X := fullLevelScheme K N
private abbrev M := (fullLevelSchemeOver K N hn h3).hom
private abbrev Marks (W : WeierstrassCurve K) [W.IsElliptic] := (gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W))
private abbrev pt (W : WeierstrassCurve K) [W.IsElliptic] (a : Marks (N := N) W) :=
  classifyFullLevel (X := weierstrassEllObj W) a (closedPoint K)
include hn in
omit [IsAlgClosed K] [NeZero N] in
private theorem invertible_in_field {L : Type} [Field L] (b : Spec (.of L) ⟶ Spec (.of K)) :
    (N : L) ≠ 0 := by
  simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage b).hom).mpr hn

include hn in
private theorem root_surj {L : Type} [Field L] [IsSepClosed L] (b : Spec (.of L) ⟶ Spec (.of K)) :
    Function.Surjective (markedFieldWeilRoot (N := N) b) := by
  let : NeZero (N : K) := ⟨hn⟩
  let : NeZero (N : L) := ⟨invertible_in_field hn b⟩
  let f := (Spec.preimage b).hom
  let m := restrictRootsOfUnity f N
  have hi : Function.Injective m := by
    intro x y he
    apply Subtype.ext
    apply Units.ext
    exact f.injective (congrArg (fun z : rootsOfUnity N L => ((z : Lˣ) : L)) he)
  have hc : Nat.card (rootsOfUnity N K) = Nat.card (rootsOfUnity N L) := by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  intro y
  obtain ⟨x,hx⟩ := ((Nat.bijective_iff_injective_and_card m).mpr ⟨hi,hc⟩).surjective y.toMul
  exact ⟨.ofMul x, congrArg Additive.ofMul hx⟩

include h3 in
/-- On each full-level component, one geometric generic presentation suffices
to compute the pairing of every closed marking, including at tame level three. -/
theorem exists_constant_pairing_on_component_of_goodReduction
    (hlaw : ∀ ζ, HasGoodReductionWeilSpecialization hn ζ) (x : X (K := K) (N := N)) :
    ∃ ζ : Additive (rootsOfUnity N K), ∀ (V : WeierstrassCurve K) [V.IsElliptic]
      (β : Marks (N := N) V), pt V β ∈ connectedComponent x → fullLevelWeilPairing V N hn β = ζ := by
  let C := component K N hn h3 x
  let i := componentInclusion K N hn h3 x
  let m := M hn h3
  let L := AlgebraicClosure C.functionField
  let a := Spec.map (CommRingCat.ofHom (algebraMap C.functionField L)) ≫ C.fromSpecStalk (genericPoint C) ≫ i
  obtain ⟨U,hU,α₀,hα₀⟩ := exists_equation_at_local_fullLevel hn h3 (A := L) a
  let : U.IsElliptic := hU
  let k₀ := a ≫ m
  obtain ⟨ζ,hζ⟩ := root_surj hn k₀ (markedFieldWeilValue U k₀ (invertible_in_field hn k₀) α₀)
  refine ⟨ζ,?_⟩
  intro V hV β hβin
  let : V.IsElliptic := hV
  let aS := classifyFullLevel (X := weierstrassEllObj V) β
  let v : Spec (.of K) ⟶ C := IsOpenImmersion.lift i aS (by
    rintro z ⟨t,rfl⟩
    rw [Subsingleton.elim t (closedPoint K)]
    exact ⟨⟨aS (closedPoint K),hβin⟩,rfl⟩)
  have hv : v ≫ i = aS := IsOpenImmersion.lift_fac _ _ _
  let z := v (closedPoint K)
  have hc : IsClosed ({z} : Set C) := by
    apply isClosed_singleton_of_section (f := i ≫ m)
    rw [← Category.assoc, hv]
    exact classifyFullLevel_comp_structure hn h3 β
  let A := C.presheaf.stalk z
  let : IsDiscreteValuationRing A := component_stalk_isDVR hn h3 x z hc
  let o := C.fromSpecStalk z ≫ i
  obtain ⟨W,hW,α,hα⟩ := exists_equation_at_local_fullLevel hn h3 (A := A) o
  let : W.IsElliptic := hW
  let b := o ≫ m
  let d := algebraMap A C.functionField
  let j := (algebraMap C.functionField L).comp d
  let s := (Scheme.stalkClosedPointTo v).hom
  have hj : Spec.map (CommRingCat.ofHom j) ≫ o = a := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    congr 1
    change Spec.map (CommRingCat.ofHom d) ≫ C.fromSpecStalk z ≫ i = _
    rw [← Category.assoc]
    exact congrArg (· ≫ i) (C.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec C).specializes trivial))
  have hs : Spec.map (CommRingCat.ofHom s) ≫ o = aS := by
    rw [← Category.assoc, CommRingCat.ofHom_hom, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hv]
  let : (W.map j).IsElliptic := WeierstrassCurve.instIsEllipticMap W j
  let : (W.map s).IsElliptic := WeierstrassCurve.instIsEllipticMap W s
  let bg := Spec.map (CommRingCat.ofHom j) ≫ b
  let bs := Spec.map (CommRingCat.ofHom s) ≫ b
  have hg : bg = k₀ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) hj)
  have hbs : bs = 𝟙 _ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ m) hs).trans (classifyFullLevel_comp_structure hn h3 β))
  let αg := localMarkBaseChange W b α j
  let αs := localMarkBaseChange W b α s
  have hcg : classifyFullLevel αg = classifyFullLevel α₀ := by rw [classify_localMarkBaseChange,hα,hα₀,hj]
  have hcs : classifyFullLevel αs = aS := by rw [classify_localMarkBaseChange,hα,hs]
  have hsval := hlaw ζ A L b W α j s ((algebraMap C.functionField L).injective.comp (IsFractionRing.injective _ _))
    (inferInstanceAs (IsLocalHom (Scheme.stalkClosedPointTo v).hom))
    ((markedFieldWeilValue_eq_of_classify_eq hn h3 bg k₀ (invertible_in_field hn bg) αg α₀ hcg).trans
      (hζ.symm.trans (congrArg (markedFieldWeilRoot · ζ) hg.symm)))
  have hr : markedFieldWeilRoot bs ζ = ζ := by
    rw [hbs, markedFieldWeilRoot, Spec.preimage_id]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    rfl
  have hβ : markedFieldWeilValue V (𝟙 _) hn β = fullLevelWeilPairing V N hn β := by congr 1
  exact hβ.symm.trans ((markedFieldWeilValue_eq_of_classify_eq hn h3 bs (𝟙 _)
    (invertible_in_field hn bs) αs β hcs).symm.trans (hsval.trans hr))

variable {p : ℕ} [Fact p.Prime] [CharP K p]

include p h3 hn in
private theorem move_mark_to_component (V : WeierstrassCurve K) [V.IsElliptic] (β : Marks (N := N) V)
    (x : X (K := K) (N := N)) :
    ∃ γ : Marks (N := N) V, pt V γ ∈ connectedComponent x := by
  by_cases h4 : 4 ≤ N
  · obtain ⟨c,hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hn h4
    obtain ⟨d,hd⟩ := diagonal_moves_into hn h3 hc (pt V β) x
    exact ⟨changeMark (secondDiagonal N d) β, by
      change classifyFullLevel (changeMark (secondDiagonal N d) β) (closedPoint K) ∈ _
      rw [classify_changeMark hn h3]
      exact hd⟩
  have he : N = 3 := by omega
  subst N
  by_cases hb : pt V β ∈ connectedComponent x
  · exact ⟨β,hb⟩
  obtain ⟨γ,hγ⟩ := IgusaHesseComponent.classify_conjugateFullLevel (X := weierstrassEllObj V) hn β
  have hm := congrArg (fun z : Spec (.of K) ⟶ fullLevelScheme K 3 => z (closedPoint K)) hγ
  have hy : ConnectedComponents.mk (pt V γ) ≠ ConnectedComponents.mk (pt V β) := by
    change ConnectedComponents.mk (classifyFullLevel γ (closedPoint K)) ≠ _
    rw [show (classifyFullLevel γ (closedPoint K)) = IgusaHesseComponent.conjugateFullLevel hn (pt V β) from hm]
    exact conjugate_changes_component hn _
  have hx : ConnectedComponents.mk x ≠ ConnectedComponents.mk (pt V β) := fun h =>
    hb (ConnectedComponents.coe_eq_coe'.mp h.symm)
  obtain ⟨y,_,hu⟩ := (Nat.card_eq_two_iff' (ConnectedComponents.mk (pt V β))).mp (levelThree_cardComponents hn)
  exact ⟨γ, ConnectedComponents.coe_eq_coe'.mp ((hu _ hy).trans (hu _ hx).symm)⟩

include p h3 in
/-- Good reduction identifies the field-valued Weil pairing with connected
components for every pair of full markings, even on different elliptic curves. -/
theorem pairing_eq_iff_component_all_tame_of_goodReduction
    (hlaw : ∀ ζ, HasGoodReductionWeilSpecialization hn ζ)
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic]
    (α : Marks (N := N) W) (β : Marks (N := N) V) :
    fullLevelWeilPairing W N hn α = fullLevelWeilPairing V N hn β ↔
      ConnectedComponents.mk (pt W α) = ConnectedComponents.mk (pt V β) := by
  obtain ⟨ζ,hζ⟩ := exists_constant_pairing_on_component_of_goodReduction hn h3 hlaw (pt W α)
  have ha := hζ W α (mem_connectedComponent)
  refine ⟨fun h => ?_,fun h => ha.trans (hζ V β (ConnectedComponents.coe_eq_coe'.mp h.symm)).symm⟩
  obtain ⟨γ,hγ⟩ := move_mark_to_component (p := p) hn h3 V β (pt W α)
  have hb : fullLevelWeilPairing V N hn γ = fullLevelWeilPairing V N hn β := (hζ V γ hγ).trans (ha.symm.trans h)
  exact (ConnectedComponents.coe_eq_coe'.mpr hγ).symm.trans
    ((fullLevelWeilPairing_eq_iff_component_of_j_eq_all_tame (p := p) hn h3 V V rfl γ β).mp hb)

include p h3 in
/-- Each primitive Weil root specifies one connected component at every
fine tame level. The characterizing equivalence ranges over all elliptic
curves over the algebraically closed ground field. -/
theorem existsUnique_component_of_root_of_goodReduction
    (hlaw : ∀ ζ, HasGoodReductionWeilSpecialization hn ζ)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    ∃! C : ConnectedComponents (X (K := K) (N := N)),
      ∀ (V : WeierstrassCurve K) [V.IsElliptic] (β : Marks (N := N) V),
        fullLevelWeilPairing V N hn β = ζ ↔ ConnectedComponents.mk (pt V β) = C := by
  let W := WeierstrassCurve.ofJ (0 : K)
  obtain ⟨B⟩ := nonempty_weilBases W N hn ζ hζ
  let e := fullLevelEquivBasis W N hn
  let α := e.symm B.val
  have ha : fullLevelWeilPairing W N hn α = ζ := by
    change TauCeti.Isogeny.weilPairingBilin W N hn ((e (e.symm B.val)) 0) ((e (e.symm B.val)) 1) = _
    rw [e.apply_symm_apply]
    exact B.property
  refine ⟨ConnectedComponents.mk (pt W α),fun V _ β => ?_,fun C hc => ((hc W α).mp ha).symm⟩
  rw [← ha]
  exact pairing_eq_iff_component_all_tame_of_goodReduction (p := p) hn h3 hlaw V W β α

/-- Evaluation at the ground-field point identifies the prescribed
supersingular markings with the actual centers on the anchor's component. -/
noncomputable def supersingularCentersEquiv_of_goodReduction (T : Mark K p N)
    (hlaw : ∀ ζ, HasGoodReductionWeilSpecialization T.tame ζ) :
    SupersingularPoints K p N T.tame (fullLevelWeilPairing T.model.equation N T.tame T.marking) ≃
      T.SupersingularPointsOn := by
  let ζ := fullLevelWeilPairing T.model.equation N T.tame T.marking
  let f (y : SupersingularPoints K p N T.tame ζ) : T.SupersingularPointsOn := by
    refine ⟨y.val (closedPoint K),?_⟩
    obtain ⟨s,α,hy⟩ := y.property
    have H := (pairing_eq_iff_component_all_tame_of_goodReduction (p := p) T.tame T.fine hlaw
      s.equation T.model.equation α.val T.marking).mp α.property
    refine ⟨?_,s,α.val,congrArg (fun m => m (closedPoint K)) hy⟩
    rw [← hy,← SetLike.mem_coe,componentOpen_coe]
    exact ConnectedComponents.coe_eq_coe'.mp H
  apply Equiv.ofBijective f
  refine ⟨fun a b h => T.supersingularPoint_injective ζ (congrArg Subtype.val h),?_⟩
  intro z
  obtain ⟨s,α,hα⟩ := z.property.2
  have hz : z.val ∈ connectedComponent T.point := z.property.1
  have hζ := (pairing_eq_iff_component_all_tame_of_goodReduction (p := p) T.tame T.fine hlaw
    s.equation T.model.equation α T.marking).mpr (ConnectedComponents.coe_eq_coe'.mpr (by change classifyFullLevel α (closedPoint K) ∈ connectedComponent T.point; rwa [hα]))
  exact ⟨⟨classifyFullLevel α,s,⟨α,hζ⟩,rfl⟩,Subtype.ext hα⟩

#print axioms existsUnique_component_of_root_of_goodReduction
#print axioms supersingularCentersEquiv_of_goodReduction
#print axioms pairing_eq_iff_component_all_tame_of_goodReduction
#print axioms exists_constant_pairing_on_component_of_goodReduction
end
end IgusaPrescribedPairing

