import IgusaPrescribedGeneric
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo

/-! # The determinant action on the connected full-level components -/

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite
open TauCeti TauCeti.AlgebraicGeometry
open WeierstrassCurve IgusaPrincipalMass IgusaTameAction IgusaFullLevelUniversal IgusaMarkedTower
open IgusaTameComponents IgusaTameCuspInertia NajmanSupersingular Matrix
open scoped MatrixGroups

namespace IgusaPrescribedPairing

noncomputable section

attribute [local instance] Classical.decEq

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]
  (hN : (N : K) ≠ 0) (h4 : 4 ≤ N)

private abbrev h3 := (by decide : 3 ≤ 4).trans h4
private abbrev X := fullLevelScheme K N
private abbrev G (N : ℕ) := GL (Fin 2) (ZMod N)

section ComponentAction
variable (hlevel : 3 ≤ N)

private def perm (g : G N) : Equiv.Perm (ConnectedComponents (X (K := K) (N := N))) where
  toFun := (schemeIso hN hlevel g).hom.continuous.connectedComponentsMap
  invFun := (schemeIso hN hlevel g⁻¹).hom.continuous.connectedComponentsMap
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    simp only [Continuous.connectedComponentsMap_mk]
    change ConnectedComponents.mk (((schemeIso hN hlevel g).hom ≫
      (schemeIso hN hlevel g⁻¹).hom) x) = _
    rw [← schemeIso_mul, mul_inv_cancel, schemeIso_one]
    rfl
  right_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    simp only [Continuous.connectedComponentsMap_mk]
    change ConnectedComponents.mk (((schemeIso hN hlevel g⁻¹).hom ≫
      (schemeIso hN hlevel g).hom) x) = _
    rw [← schemeIso_mul, inv_mul_cancel, schemeIso_one]
    rfl

/-- The right action of changes of basis on the connected components of the fine scheme. -/
def componentAction : G N →* (Equiv.Perm (ConnectedComponents (X (K := K) (N := N))))ᵐᵒᵖ where
  toFun g := MulOpposite.op (perm hN hlevel g)
  map_one' := by
    apply MulOpposite.unop_injective
    ext q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    change ConnectedComponents.mk ((schemeIso hN hlevel 1).hom x) = _
    rw [schemeIso_one]
    rfl
  map_mul' g h := by
    apply MulOpposite.unop_injective
    ext q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    change ConnectedComponents.mk ((schemeIso hN hlevel (g * h)).hom x) =
      ConnectedComponents.mk (((schemeIso hN hlevel g).hom ≫
        (schemeIso hN hlevel h).hom) x)
    rw [schemeIso_mul]

omit [IsAlgClosed K] in
theorem componentAction_apply (g : G N) (x : X (K := K) (N := N)) :
    (componentAction hN hlevel g).unop (ConnectedComponents.mk x) =
      ConnectedComponents.mk ((schemeIso hN hlevel g).hom x) := rfl

end ComponentAction

include p in
private theorem componentAction_upper (r : ZMod N) :
    componentAction hN (h3 h4) (upperUnipotent r) = 1 := by
  apply MulOpposite.unop_injective
  ext q
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  exact upperUnipotent_preserves_component (p := p) hN h4 r x

private def lower (r : ZMod N) : G N :=
  SpecialLinearGroup.toGL
    (SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) (by decide) r)

private def weyl (N : ℕ) : G N :=
  SpecialLinearGroup.toGL (⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩ : SL(2, ZMod N))

omit [NeZero N] in
private theorem weyl_mul_upper (r : ZMod N) :
    weyl N * upperUnipotent (-r) = lower r * weyl N := by
  apply GeneralLinearGroup.ext
  intro i j
  have H := SpecialLinearGroup.coe_transvection_zero_one (R := ZMod N) (by decide) (-r)
  have J := SpecialLinearGroup.coe_transvection_one_zero (R := ZMod N) (by decide) r
  let M : Matrix (Fin 2) (Fin 2) (ZMod N) := !![0, -1; 1, 0]
  let U : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    ↑(SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) (-r))
  let L : Matrix (Fin 2) (Fin 2) (ZMod N) :=
    ↑(SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) (by decide) r)
  change (M * U) i j = (L * M) i j
  dsimp only [U, L, M]
  rw [H, J]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

include p in
private theorem componentAction_lower (r : ZMod N) :
    componentAction hN (h3 h4) (lower r) = 1 := by
  have H := congrArg (componentAction hN (h3 h4)) (weyl_mul_upper (N := N) r)
  rw [map_mul, map_mul, componentAction_upper (p := p) hN h4, mul_one] at H
  exact mul_right_cancel (H.symm.trans (one_mul _).symm)

include p in
/-- Every determinant-one matrix preserves every connected full-level component. -/
theorem componentAction_sl (g : SL(2, ZMod N)) :
    componentAction hN (h3 h4) (SpecialLinearGroup.toGL g) = 1 := by
  let f := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))
  let a := (componentAction hN (h3 h4)).comp (SpecialLinearGroup.toGL.comp f)
  obtain ⟨g₀, hg₀⟩ := SpecialLinearGroup.map_intCast_zmod_surjective g
  have hsub : Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct (Fin 2) ℤ → SL(2, ℤ))) ≤ a.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, r⟩, rfl⟩
    change componentAction hN (h3 h4) (SpecialLinearGroup.toGL
      (f (SpecialLinearGroup.transvection hij r))) = 1
    dsimp only [f]
    rw [SpecialLinearGroup.map_transvection]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact componentAction_upper (p := p) hN h4 _
    · exact componentAction_lower (p := p) hN h4 _
    · exact (hij rfl).elim
  rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top] at hsub
  have hz : a g₀ = 1 := hsub (Subgroup.mem_top g₀)
  change componentAction hN (h3 h4) (SpecialLinearGroup.toGL (f g₀)) = 1 at hz
  exact (congrArg (fun h => componentAction hN (h3 h4) (SpecialLinearGroup.toGL h)) hg₀).symm.trans hz

omit [IsAlgClosed K] in
/-- Triviality on the special linear group makes the component action depend on the determinant. -/
theorem componentAction_eq_diagonal_of_sl (hlevel : 3 ≤ N)
    (hsl : ∀ b : SL(2, ZMod N), componentAction hN hlevel (SpecialLinearGroup.toGL b) = 1)
    (g : G N) :
    componentAction hN hlevel g =
      componentAction hN hlevel (secondDiagonal N (GeneralLinearGroup.det g)) := by
  let d := secondDiagonal N (GeneralLinearGroup.det g)
  let a := g * d⁻¹
  have ha : GeneralLinearGroup.det a = 1 := by
    change GeneralLinearGroup.det (g * (secondDiagonal N (GeneralLinearGroup.det g))⁻¹) = 1
    rw [map_mul, map_inv, det_secondDiagonal, mul_inv_cancel]
  let b := SpecialLinearGroup.toGLKerEquiv.symm ⟨a, ha⟩
  have hb : SpecialLinearGroup.toGL b = a :=
    congrArg Subtype.val (SpecialLinearGroup.toGLKerEquiv.apply_symm_apply ⟨a, ha⟩)
  have hc : componentAction hN hlevel a = 1 :=
    hb ▸ hsl b
  have hm : g = a * d := by
    change g = (g * d⁻¹) * d
    rw [_root_.mul_assoc, inv_mul_cancel, _root_.mul_one]
  calc
    componentAction hN hlevel g = componentAction hN hlevel (a * d) :=
      congrArg (componentAction hN hlevel) hm
    _ = componentAction hN hlevel d := by rw [map_mul, hc, one_mul]

include p in
/-- The change-of-basis action on components depends only on the determinant. -/
theorem componentAction_eq_diagonal (g : G N) :
    componentAction hN (h3 h4) g =
      componentAction hN (h3 h4) (secondDiagonal N (GeneralLinearGroup.det g)) :=
  componentAction_eq_diagonal_of_sl hN (h3 h4) (componentAction_sl (p := p) hN h4) g

/-- A change of basis fixes the Weil pairing of a full marking exactly when its
determinant is one. -/
theorem fullLevelWeilPairing_changeMark_eq_iff_det_one (W : WeierstrassCurve K) [W.IsElliptic]
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W))) (g : G N) :
    fullLevelWeilPairing W N hN (changeMark g α) = fullLevelWeilPairing W N hN α ↔
      GeneralLinearGroup.det g = 1 := by
  let e := fullLevelEquivBasis W N hN
  rw [pairing_changeMark]
  constructor
  · intro h
    have hs : ((GeneralLinearGroup.det g : ZMod N) - 1) • fullLevelWeilPairing W N hN α = 0 := by
      rwa [sub_smul, one_smul, sub_eq_zero]
    exact Units.ext (sub_eq_zero.mp
      ((Isogeny.isAlt_weilPairingBilin W N hN).eq_zero_of_smul_apply_basis_eq_zero (e α)
        (Isogeny.separatingLeft_weilPairingBilin W N hN) hs))
  · intro h
    rw [h, Units.val_one, one_smul]

set_option maxHeartbeats 800000 in
include p h4 in
/-- For any elliptic curve over the algebraically closed ground field, two full
markings lie on the same connected component exactly when their Weil pairings
agree. The first marked generators may differ. -/
theorem fullLevelWeilPairing_eq_iff_component_same_curve
    (W : WeierstrassCurve K) [W.IsElliptic]
    (α β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W))) :
    fullLevelWeilPairing W N hN α = fullLevelWeilPairing W N hN β ↔
      ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K)) =
        ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj W) β (closedPoint K)) := by
  let e := fullLevelEquivBasis W N hN
  obtain ⟨g, hg⟩ := (basisMatrixEquiv (e α)).surjective (e β)
  have he : changeMark g α = β := e.injective ((basis_changeMark W hN g α).trans hg)
  let d := GeneralLinearGroup.det g
  let a := classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K)
  let b := classifyFullLevel (X := weierstrassEllObj W) β (closedPoint K)
  have hd : fullLevelWeilPairing W N hN β = (d : ZMod N) • fullLevelWeilPairing W N hN α :=
    (congrArg (fullLevelWeilPairing W N hN) he).symm.trans (pairing_changeMark W hN g α)
  let c (v : (ZMod N)ˣ) := ConnectedComponents.mk ((diagIso hN (h3 h4) v).hom a)
  have hb : ConnectedComponents.mk b = c d := by
    have H := congrArg (fun m : Spec (.of K) ⟶ X => m (closedPoint K))
      (classify_changeMark (E := weierstrassEllObj W) hN (h3 h4) g α)
    rw [he] at H
    exact (congrArg ConnectedComponents.mk H).trans
      ((componentAction_apply hN (h3 h4) g a).symm.trans
        ((congrArg (fun x => x.unop (ConnectedComponents.mk a))
          (componentAction_eq_diagonal (p := p) hN h4 g)).trans
            (componentAction_apply hN (h3 h4) _ a)))
  have ha : ConnectedComponents.mk a = c 1 := by
    dsimp only [c, diagIso]
    rw [map_one, schemeIso_one]
    rfl
  obtain ⟨x, hx⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hN h4
  have hc : Function.Injective c :=
    (diagonal_componentOrbit_bijective hN (h3 h4) hx
      (IgusaAllTame.card_geometric_components (p := p) hN h4).ge a).1
  constructor
  · intro h
    have hs : ((d : ZMod N) - 1) • fullLevelWeilPairing W N hN α = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero, ← hd, h]
    have heq : d = 1 := Units.ext (sub_eq_zero.mp
      ((Isogeny.isAlt_weilPairingBilin W N hN).eq_zero_of_smul_apply_basis_eq_zero (e α)
        (Isogeny.separatingLeft_weilPairingBilin W N hN) hs))
    exact ha.trans ((congrArg c heq).symm.trans hb.symm)
  · intro h
    have heq : d = 1 := hc (hb.symm.trans (h.symm.trans ha))
    rw [hd, heq, Units.val_one, one_smul]

set_option maxHeartbeats 800000 in
include p h4 in
/-- The comparison on one fixed j-fibre is independent of the Weierstrass models
used to present its geometric points. -/
theorem fullLevelWeilPairing_eq_iff_component_of_j_eq
    (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] (hj : W.j = V.j)
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W)))
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj V))) :
    fullLevelWeilPairing W N hN α = fullLevelWeilPairing V N hN β ↔
      ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj W) α (closedPoint K)) =
        ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj V) β (closedPoint K)) := by
  obtain ⟨f, hf⟩ := exists_modelHom_of_j_eq hj
  let β' := (ModuliProblem.gamma (Spec (.of K)) N).map f.op β
  have he : fullLevelWeilPairing W N hN β' = fullLevelWeilPairing V N hN β :=
    fullLevelWeilPairing_map f hf N hN β
  have hc : classifyFullLevel (X := weierstrassEllObj W) β' = classifyFullLevel (X := weierstrassEllObj V) β :=
    (classifyFullLevel_map f β).trans ((congrArg (· ≫ classifyFullLevel (X := weierstrassEllObj V) β) hf).trans
      (Category.id_comp _))
  have H := fullLevelWeilPairing_eq_iff_component_same_curve (p := p) hN h4 W α β'
  rwa [he, hc] at H

include p h4 in
/-- The prescribed supersingular points lie on the chosen component when the
supersingular j-invariant is unique and the chosen marking has that pairing. -/
theorem containsPairingPoints_of_unique_supersingular_j (T : Mark K p N)
    (hj : ∀ s : SupersingularModel K p, s.equation.j = T.model.equation.j)
    (ζ : Additive (rootsOfUnity N K))
    (hζ : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ) :
    T.ContainsPairingPoints ζ := by
  intro a
  obtain ⟨s, β, hb⟩ := a.property
  have H := (fullLevelWeilPairing_eq_iff_component_of_j_eq (p := p) T.tame h4
    s.equation T.model.equation (hj s) β.val T.marking).mp
    (β.property.trans hζ.symm)
  change ConnectedComponents.mk (classifyFullLevel (X := weierstrassEllObj s.equation) β.val (closedPoint K)) =
    ConnectedComponents.mk T.point at H
  rw [← SetLike.mem_coe, componentOpen_coe, ← hb]
  exact ConnectedComponents.coe_eq_coe'.mp H

omit [Fact p.Prime] [CharP K p] in
include h4 in
/-- In characteristic two, the whole prescribed supersingular fibre lies on the
component through any supersingular marking with that pairing. -/
theorem containsPairingPoints_char_two [CharP K 2] (T : Mark K 2 N)
    (ζ : Additive (rootsOfUnity N K))
    (hζ : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ) :
    T.ContainsPairingPoints ζ :=
  containsPairingPoints_of_unique_supersingular_j h4 T
    (fun s => (isSupersingular_iff_j_eq_zero_of_char_two.mp s.supersingular).trans
      (isSupersingular_iff_j_eq_zero_of_char_two.mp T.model.supersingular).symm) ζ hζ

omit [Fact p.Prime] [CharP K p] in
include h4 in
/-- In characteristic three, the whole prescribed supersingular fibre lies on the
component through any supersingular marking with that pairing. -/
theorem containsPairingPoints_char_three [CharP K 3] (T : Mark K 3 N)
    (ζ : Additive (rootsOfUnity N K))
    (hζ : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ) :
    T.ContainsPairingPoints ζ :=
  containsPairingPoints_of_unique_supersingular_j h4 T
    (fun s => (isSupersingular_iff_j_eq_zero_of_char_three.mp s.supersingular).trans
      (isSupersingular_iff_j_eq_zero_of_char_three.mp T.model.supersingular).symm) ζ hζ

omit [Fact p.Prime] [CharP K p] in
/-- In characteristic two, the supersingular fibre of every tame level with a
prescribed primitive pairing lies on the component through a mark of that pairing. -/
theorem containsPairingPoints_char_two_all_tame [CharP K 2] (T : Mark K 2 N)
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N)
    (hmark : fullLevelWeilPairing T.model.equation N T.tame T.marking = ζ) :
    T.ContainsPairingPoints ζ := by
  by_cases hn : 4 ≤ N
  · exact containsPairingPoints_char_two hn T ζ hmark
  have he : N = 3 := by have := T.fine; omega
  subst N
  have hc := card_supersingularPoints_nat (p := 2) (N := 3) (K := K) (by decide)
    (by decide) T.tame ζ hζ
  rw [IgusaLevelThreeBinary.principalIndex_three] at hc
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv] at hc
  obtain ⟨hu, _⟩ := Nat.card_eq_one_iff_unique.mp hc
  let b : SupersingularPoints K 2 3 T.tame ζ :=
    ⟨classifyFullLevel (X := weierstrassEllObj T.model.equation) T.marking,
      T.model, ⟨T.marking, hmark⟩, rfl⟩
  intro a
  change a.val (closedPoint K) ∈ componentOpen K 3 T.tame T.fine T.point
  rw [hu.elim a b, ← SetLike.mem_coe, componentOpen_coe]
  exact mem_connectedComponent

#print axioms componentAction_sl
#print axioms componentAction_eq_diagonal
#print axioms fullLevelWeilPairing_eq_iff_component_same_curve
#print axioms fullLevelWeilPairing_eq_iff_component_of_j_eq
#print axioms containsPairingPoints_char_two
#print axioms containsPairingPoints_char_three
#print axioms containsPairingPoints_char_two_all_tame

end
end IgusaPrescribedPairing
