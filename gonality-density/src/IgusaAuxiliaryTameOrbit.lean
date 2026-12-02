import IgusaAuxiliaryModuli
import IgusaAllTameExactMass
import Theorem12CongruenceIndexGeometric

/-! Geometric fibres of the forgetful map between two fine tame levels. -/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaFullLevelUniversal IgusaPrincipalMass IgusaTameAction IgusaTameComponents
open IsLocalRing MonoidalCategory MonObj
open scoped MatrixGroups

namespace IgusaAuxiliaryTameOrbit

noncomputable section

open Matrix

variable {K Ω : Type} [Field K] [Field Ω] {N M : ℕ} [NeZero N] [NeZero M]

omit [NeZero N] in
/-- In invertible level, every full basis on the same elliptic curve is a change of
basis from any chosen full basis. -/
theorem exists_changeMark (hΩM : (M : Ω) ≠ 0) (s : Spec (.of Ω) ⟶ Spec (.of K))
    (E : EllipticCurveGeom (Spec (.of Ω)))
    (α β : (gamma (Spec (.of K)) M).obj (op (EllObj.mk (Spec (.of Ω)) s E))) :
    ∃ g : GL (Fin 2) (ZMod M), changeMark g α = β := by
  let X := EllObj.mk (Spec (.of Ω)) s E
  let a := gammaEquiv X α
  let b := gammaEquiv X β
  have ha : Function.Injective a.val := a.property.injective hΩM
  have hb : Function.Injective b.val := b.property.injective hΩM
  have hRange := b.property.range_eq_ker.trans a.property.range_eq_ker.symm
  let aEquiv := MonoidHom.ofInjective (f := a.val) ha
  let bEquiv := MonoidHom.ofInjective (f := b.val) hb
  let transport := MulEquiv.subgroupCongr hRange
  let e := bEquiv.trans (transport.trans aEquiv.symm)
  obtain ⟨g, hg⟩ := (zmodProdMulAutEquiv M).surjective e
  refine ⟨g, ?_⟩
  apply (gammaEquiv X).injective
  apply Subtype.ext
  rw [changeMark, gammaEquiv_gammaAction_hom_app]
  apply MonoidHom.ext
  intro v
  change a.val (zmodProdMulAutEquiv M g v) = b.val v
  rw [hg]
  change (aEquiv (aEquiv.symm (transport (bEquiv v)))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

omit [NeZero N] in
theorem eq_one_of_changeMark_eq_self (hΩM : (M : Ω) ≠ 0)
    (s : Spec (.of Ω) ⟶ Spec (.of K)) (E : EllipticCurveGeom (Spec (.of Ω)))
    (α : (gamma (Spec (.of K)) M).obj (op (EllObj.mk (Spec (.of Ω)) s E)))
    (g : GL (Fin 2) (ZMod M)) (h : changeMark g α = α) : g = 1 := by
  let X := EllObj.mk (Spec (.of Ω)) s E
  let a := gammaEquiv X α
  have ha : Function.Injective a.val := a.property.injective hΩM
  apply (zmodProdMulAutEquiv M).injective
  apply MulEquiv.ext
  intro v
  apply ha
  have he := congrArg (fun β ↦ (gammaEquiv X β).val v) h
  simp only [changeMark, map_one] at he ⊢
  exact he

open IgusaAuxiliaryModuli

section FibreGL

variable (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)
    (h3N : 3 ≤ N) (h3M : 3 ≤ M)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two points in the geometric fibre differ by a general-linear matrix whose
reduction fixes both retained level generators. -/
theorem exists_gl_of_forgetLevel_eq [IsAlgClosed Ω]
    (x z : Spec (.of Ω) ⟶ fullLevelScheme K M)
    (h : x ≫ forgetLevel hNM hN hM h3N h3M = z ≫ forgetLevel hNM hN hM h3N h3M) :
    ∃ g : GL (Fin 2) (ZMod M), reduceGL hNM g = 1 ∧
      z = x ≫ (schemeIso hM h3M g).hom := by
  let s := x ≫ (fullLevelSchemeOver K M hM h3M).hom
  let t := z ≫ (fullLevelSchemeOver K M hM h3M).hom
  have hΩM : (M : Ω) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage s).hom).mpr hM
  have hΩN : (N : Ω) ≠ 0 := by
    simpa only [map_natCast] using (_root_.map_ne_zero (Spec.preimage s).hom).mpr hN
  obtain ⟨E, α, hα⟩ := classifyFullLevel_surjective_strictlyHenselian hM h3M s x rfl
  obtain ⟨F, β, hβ⟩ := classifyFullLevel_surjective_strictlyHenselian hM h3M t z rfl
  let X := EllObj.mk (Spec (.of Ω)) s E
  let Y := EllObj.mk (Spec (.of Ω)) t F
  let r := restrictLevel hNM hN hM
  change classifyFullLevel α = x at hα
  change classifyFullLevel β = z at hβ
  rw [← hα, ← hβ, classify_forgetLevel, classify_forgetLevel] at h
  have h' : classifyFullLevel (r.app (op X) α) =
      𝟙 (Spec (.of Ω)) ≫ classifyFullLevel (r.app (op Y) β) := h.trans (Category.id_comp _).symm
  obtain ⟨σ, hσ, he⟩ :=
    (classifyFullLevel_eq_iff_strictlyHenselian hN h3N rfl rfl
      (r.app (op X) α) (r.app (op Y) β) (𝟙 _)).mp h'
  let β' := (gamma (Spec (.of K)) M).map σ.op β
  have hβ' : classifyFullLevel β' = z := by
    dsimp only [β']
    rw [classifyFullLevel_map, hσ, Category.id_comp, hβ]
  have hr : r.app (op X) β' = r.app (op X) α := by
    have hnat := NatTrans.naturality_apply r σ.op β
    exact hnat.symm.trans he
  obtain ⟨g, hg⟩ := exists_changeMark hΩM s E α β'
  refine ⟨g, ?_, ?_⟩
  · rw [← hg, restrictLevel_changeMark] at hr
    exact eq_one_of_changeMark_eq_self hΩN s E _ _ hr
  · rw [← hβ', ← hg, classify_changeMark, hα]

end FibreGL

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]

include p

omit [NeZero N] in
/-- A determinant-one matrix keeps each point on its connected component. -/
theorem sl_stabilizes_point (hM : (M : K) ≠ 0) (h3M : 3 ≤ M)
    (x : fullLevelScheme K M) (g : SL(2, ZMod M)) :
    (schemeIso hM h3M (SpecialLinearGroup.toGL g)).hom x ∈ connectedComponent x := by
  obtain ⟨T, hT⟩ := IgusaAllTame.exists_mark_on_component (p := p) hM h3M x
  let a := (schemeIso hM h3M (SpecialLinearGroup.toGL g)).hom
  have ht := Theorem12.tameComponent_stable T g
  change a T.point ∈ (componentOpen K M hM h3M T.point : Set (fullLevelScheme K M)) at ht
  rw [componentOpen_coe] at ht
  have hx : x ∈ connectedComponent T.point := hT ▸ mem_connectedComponent
  have hax : a x ∈ connectedComponent (a T.point) :=
    a.homeomorph.image_connectedComponent T.point ▸ ⟨x, hx, rfl⟩
  rwa [← connectedComponent_eq ht, hT] at hax

omit [NeZero N] in
/-- At tame levels at least four, staying on one component forces determinant one. -/
theorem det_eq_one_of_same_component (hM : (M : K) ≠ 0) (h4M : 4 ≤ M)
    (x : fullLevelScheme K M) (g : GL (Fin 2) (ZMod M))
    (hx : (schemeIso hM (by omega) g).hom x ∈ connectedComponent x) :
    GeneralLinearGroup.det g = 1 := by
  classical
  let d := GeneralLinearGroup.det g
  let s := (secondDiagonal M d)⁻¹ * g
  have hs : s ∈ GeneralLinearGroup.det.ker := by
    change GeneralLinearGroup.det ((secondDiagonal M d)⁻¹ * g) = 1
    rw [map_mul, map_inv, det_secondDiagonal, inv_mul_cancel]
  have hrs : s ∈ (SpecialLinearGroup.toGL : SL(2, ZMod M) →* GL (Fin 2) (ZMod M)).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact hs
  obtain ⟨b, hb⟩ := hrs
  have hdecomp : secondDiagonal M d * SpecialLinearGroup.toGL b = g := by
    rw [hb]
    exact mul_inv_cancel_left _ _
  let y := (diagIso hM (by omega) d).hom x
  have hy : (schemeIso hM (by omega) (SpecialLinearGroup.toGL b)).hom y ∈ connectedComponent y :=
    sl_stabilizes_point (p := p) hM (by omega) y b
  have hy' : (schemeIso hM (by omega) (SpecialLinearGroup.toGL b)).hom y ∈ connectedComponent x := by
    rw [← hdecomp, schemeIso_mul] at hx
    exact hx
  obtain ⟨c, hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hM h4M
  have hbij := diagonal_componentOrbit_bijective hM (by omega) hc
    (IgusaAllTame.card_geometric_components (p := p) hM h4M).ge x
  apply hbij.injective
  apply ConnectedComponents.coe_eq_coe'.mpr
  change y ∈ connectedComponent ((diagIso hM (by omega) 1).hom x)
  have hone : (diagIso hM (by omega) 1).hom = 𝟙 (fullLevelScheme K M) := by
    change (schemeIso hM (by omega) (secondDiagonal M 1)).hom = _
    rw [map_one, schemeIso_one]
  rw [hone]
  change y ∈ connectedComponent x
  rw [connectedComponent_eq hy', ← connectedComponent_eq hy]
  exact mem_connectedComponent

variable (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)
    (h3N : 3 ≤ N) (h3M : 3 ≤ M)

set_option backward.isDefEq.respectTransparency false in
/-- A geometric fibre of the fine tame forgetful map on a connected component is
an orbit under the kernel of determinant-one reduction. -/
theorem exists_sl_of_forgetLevel_eq [IsAlgClosed Ω]
    (x z : Spec (.of Ω) ⟶ fullLevelScheme K M)
    (h : x ≫ forgetLevel hNM hN hM h3N h3M = z ≫ forgetLevel hNM hN hM h3N h3M)
    (hc : z (closedPoint Ω) ∈ connectedComponent (x (closedPoint Ω))) :
    ∃ g : SL(2, ZMod M), SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g = 1 ∧
      z = x ≫ (schemeIso hM h3M (SpecialLinearGroup.toGL g)).hom := by
  obtain ⟨g, hred, hz⟩ := exists_gl_of_forgetLevel_eq hNM hN hM h3N h3M x z h
  have hd : GeneralLinearGroup.det g = 1 := by
    by_cases h4M : 4 ≤ M
    · apply det_eq_one_of_same_component (p := p) hM h4M (x (closedPoint Ω))
      rw [hz] at hc
      exact hc
    · have hM3 : M = 3 := by omega
      have hN3 : N = 3 := by
        have := Nat.le_of_dvd (NeZero.pos M) hNM
        omega
      subst M
      subst N
      have hcast : ZMod.castHom hNM (ZMod 3) = RingHom.id (ZMod 3) := Subsingleton.elim _ _
      change GeneralLinearGroup.map (ZMod.castHom hNM (ZMod 3)) g = 1 at hred
      rw [hcast, GeneralLinearGroup.map_id] at hred
      change g = 1 at hred
      rw [hred, map_one]
  have hg : g ∈ (SpecialLinearGroup.toGL : SL(2, ZMod M) →* GL (Fin 2) (ZMod M)).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact MonoidHom.mem_ker.mpr hd
  obtain ⟨a, ha⟩ := hg
  refine ⟨a, ?_, ?_⟩
  · apply Subtype.ext
    ext i j
    have he := congrArg (fun b : GL (Fin 2) (ZMod N) ↦ b i j) hred
    rw [← ha, GeneralLinearGroup.map_apply] at he
    exact he
  · rwa [ha]

#print axioms exists_changeMark
#print axioms eq_one_of_changeMark_eq_self
#print axioms sl_stabilizes_point
#print axioms det_eq_one_of_same_component
#print axioms exists_gl_of_forgetLevel_eq
#print axioms exists_sl_of_forgetLevel_eq

end

end IgusaAuxiliaryTameOrbit
