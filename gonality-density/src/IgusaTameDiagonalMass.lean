import IgusaSectionSevenBounds
import IgusaTameActionPairing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-! # Component mass from diagonal changes of full marking

An orbit of diagonal changes of basis meeting every component suffices for the
degree inequalities. Injectivity after moving points follows because a primitive
Weil pairing recovers the determinant of the change of basis. -/
open AlgebraicGeometry CategoryTheory Opposite IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaPrincipalMass IgusaMarkedTower NajmanSupersingular
open scoped MatrixGroups
namespace IgusaTameComponents
noncomputable section

def secondDiagonal (N : ℕ) : (ZMod N)ˣ →* GL (Fin 2) (ZMod N) :=
  TauCeti.diagGL.comp {
    toFun := fun u => ![1, u]
    map_one' := by ext i; fin_cases i <;> rfl
    map_mul' := by intro a b; ext i; fin_cases i <;> simp }

@[simp] theorem det_secondDiagonal (N : ℕ) (u : (ZMod N)ˣ) :
    Matrix.GeneralLinearGroup.det (secondDiagonal N u) = u := by
  apply Units.ext
  change (TauCeti.diagGL ![(1 : (ZMod N)ˣ),u] : Matrix (Fin 2) (Fin 2) (ZMod N)).det = _
  simp [Fin.prod_univ_two]

variable {K : Type} [Field K] {N : ℕ} [NeZero N] (hN : (N : K) ≠ 0) (hl : 3 ≤ N)

abbrev diagIso (u : (ZMod N)ˣ) := schemeIso hN hl (secondDiagonal N u)

/-- One orbit of the matrices diag(1,d) meets every connected component. -/
def DiagonalOrbit (c : fullLevelScheme K N) :=
  ∀ x : fullLevelScheme K N, ∃ d : (ZMod N)ˣ, (diagIso hN hl d).hom c ∈ connectedComponent x

theorem diagonal_moves_into {c : fullLevelScheme K N} (hc : DiagonalOrbit hN hl c)
    (x y : fullLevelScheme K N) :
    ∃ d : (ZMod N)ˣ, (diagIso hN hl d).hom x ∈ connectedComponent y := by
  obtain ⟨a,ha⟩ := hc x
  obtain ⟨b,hb⟩ := hc y
  let d := a⁻¹*b
  let e := diagIso hN hl d
  have hm : e.hom ((diagIso hN hl a).hom c) = (diagIso hN hl b).hom c := by
    have H : (diagIso hN hl a).hom ≫ e.hom = (diagIso hN hl b).hom := by
      change _ ≫ (schemeIso hN hl (secondDiagonal N d)).hom = _
      rw [← schemeIso_mul, ← map_mul]
      simp [d, diagIso]
    exact congrArg (fun f : fullLevelScheme K N ⟶ fullLevelScheme K N => f c) H
  have hs : x ∈ connectedComponent ((diagIso hN hl a).hom c) := by
    rw [← connectedComponent_eq ha]
    exact mem_connectedComponent
  have ht : e.hom x ∈ connectedComponent (e.hom ((diagIso hN hl a).hom c)) :=
    e.hom.homeomorph.image_connectedComponent _ ▸ ⟨x,hs,rfl⟩
  rw [hm, ← connectedComponent_eq hb] at ht
  exact ⟨d,ht⟩

variable [IsAlgClosed K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [CharP K p]
include hl in
private theorem pairing_eq_of_classification {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (α : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj W)))
    (β : (ModuliProblem.gamma (Spec (.of K)) N).obj (op (weierstrassEllObj V)))
    (h : classifyFullLevel α = classifyFullLevel β) :
    fullLevelWeilPairing W N hN α = fullLevelWeilPairing V N hN β := by
  obtain ⟨f,hf,he⟩ := (classifyFullLevel_eq_iff hN hl rfl rfl α β (𝟙 _)).mp
    (h.trans (Category.id_comp _).symm)
  rw [← he]
  exact fullLevelWeilPairing_map f hf N hN β

variable (T : Mark K p N)
private abbrev X := fullLevelScheme K N

omit [IsAlgClosed K] [DecidableEq K] in
private theorem scale_injective (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Function.Injective (fun c : ZMod N => c • ζ) := by
  have h₁ : hζ.zmodEquivRootsOfUnity 1 = ζ := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simpa using hζ.coe_zmodEquivRootsOfUnity_apply_natCast 1
  intro a b hab
  apply hζ.zmodEquivRootsOfUnity.injective
  have hc (z : ZMod N) : z • ζ = hζ.zmodEquivRootsOfUnity z := by
    exact (congrArg (z • ·) h₁.symm).trans (by rw [← ZMod.map_smul hζ.zmodEquivRootsOfUnity, smul_eq_mul, mul_one])
  exact (hc a).symm.trans (hab.trans (hc b))

omit [Fact p.Prime] [CharP K p] in
/-- Two original points with the same primitive pairing cannot collide after
diagonal changes of basis, even if the two changes are chosen independently. -/
theorem diagonal_center_injective (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) (a b : SupersingularPoints K p N hN ζ)
    (u v : (ZMod N)ˣ)
    (h : (diagIso hN hl u).hom (a.val (closedPoint K)) =
      (diagIso hN hl v).hom (b.val (closedPoint K))) : a = b := by
  let m : fullLevelScheme K N ⟶ Spec (.of K) := (fullLevelSchemeOver K N hN hl).hom
  let f := a.val ≫ (diagIso hN hl u).hom
  let g := b.val ≫ (diagIso hN hl v).hom
  have hf : f ≫ m = 𝟙 _ := by
    exact (Category.assoc ..).trans ((congrArg (a.val ≫ ·) (schemeIso_over hN hl _)).trans (supersingularPoint_overField K p N hN ζ hl a))
  have hg : g ≫ m = 𝟙 _ := by
    exact (Category.assoc ..).trans ((congrArg (b.val ≫ ·) (schemeIso_over hN hl _)).trans (supersingularPoint_overField K p N hN ζ hl b))
  have he : f = g := by
    have H := (comp_eq_comp_iff_of_section hf hg (𝟙 _) (closedPoint K)).mpr (by
      rw [Subsingleton.elim ((𝟙 (Spec (.of K))) (closedPoint K)) (closedPoint K)]
      exact h)
    simpa only [Category.id_comp] using H
  have huv : u = v := by
    obtain ⟨s,α,hα⟩ := a.property
    obtain ⟨t,β,hβ⟩ := b.property
    have hh := (classify_changeMark hN hl (secondDiagonal N u) α.val).trans
      ((congrArg (· ≫ (diagIso hN hl u).hom) hα).trans he)
    have hh' := (classify_changeMark hN hl (secondDiagonal N v) β.val).trans
      (congrArg (· ≫ (diagIso hN hl v).hom) hβ)
    have hv := pairing_eq_of_classification (W := s.equation) (V := t.equation) hN hl
      (changeMark (secondDiagonal N u) α.val) (changeMark (secondDiagonal N v) β.val) (hh.trans hh'.symm)
    rw [pairing_changeMark, pairing_changeMark, det_secondDiagonal, det_secondDiagonal, α.property, β.property] at hv
    exact Units.ext (scale_injective ζ hζ hv)
  subst v
  exact Subtype.ext ((cancel_mono (diagIso hN hl u).hom).mp he)

theorem mass_of_diagonalOrbit {c : X (K := K) (N := N)}
    (hc : DiagonalOrbit T.tame T.fine c) :
    (p-1)*IgusaGonality.principalIndex N ≤ 12 * T.supersingularCount := by
  classical
  have := NeZero.mk T.tame
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let ζ := Additive.ofMul hu.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N := IsPrimitiveRoot.coe_units_iff.mp (by
    change IsPrimitiveRoot (((hu.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hu.val_toRootsOfUnity_coe])
  let A := SupersingularPoints K p N T.tame ζ
  have chooseD (a : A) := diagonal_moves_into T.tame T.fine hc (a.val (closedPoint K)) T.point
  let d (a : A) := (chooseD a).choose
  let f (a : A) : T.SupersingularPointsOn :=
    ⟨(diagIso T.tame T.fine (d a)).hom (a.val (closedPoint K)), by
      rw [← SetLike.mem_coe, IgusaFullLevelUniversal.componentOpen_coe]
      exact (chooseD a).choose_spec, by
      obtain ⟨s,α,hα⟩ := a.property
      refine ⟨s,changeMark (secondDiagonal N (d a)) α.val,?_⟩
      have hh := (classify_changeMark T.tame T.fine (secondDiagonal N (d a)) α.val).trans
        (congrArg (· ≫ (diagIso T.tame T.fine (d a)).hom) hα)
      exact congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K N => m (closedPoint K)) hh⟩
  let _ := T.finite_points
  have hi : Function.Injective f := fun a b he =>
    diagonal_center_injective T.tame T.fine ζ hζ a b (d a) (d b) (congrArg Subtype.val he)
  have hc' := Nat.card_le_card_of_injective f hi
  have hr := card_supersingularPoints (Fact.out : p.Prime) T.fine T.tame ζ hζ
  have hh := (eq_div_iff (by decide : (12 : ℚ) ≠ 0)).mp hr
  rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)] at hh
  have hm : Nat.card A*12 = (p-1)*IgusaGonality.principalIndex N := by exact_mod_cast hh
  rw [← hm, mul_comm 12]
  exact Nat.mul_le_mul_right 12 hc'

/-- A diagonal orbit meeting all components puts an actual supersingular
full-level marking on each of them. -/
theorem exists_mark_of_diagonalOrbit {c : X (K := K) (N := N)}
    (hc : DiagonalOrbit hN hl c) (x : fullLevelScheme K N) :
    ∃ T : Mark K p N, connectedComponent T.point = connectedComponent x := by
  classical
  have := NeZero.mk hN
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let ζ := Additive.ofMul hu.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N := IsPrimitiveRoot.coe_units_iff.mp (by
    change IsPrimitiveRoot (((hu.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hu.val_toRootsOfUnity_coe])
  let A := SupersingularPoints K p N hN ζ
  have hindex : 0 < IgusaGonality.principalIndex N := by
    have H := IgusaGonality.two_mul_principalIndex_eq_card_SL hl
    have hp : 0 < Nat.card SL(2, ZMod N) := Nat.card_pos
    omega
  have hmass := card_supersingularPoints (Fact.out : p.Prime) hl hN ζ hζ
  have hp : 1 < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : (0 : ℚ) < Nat.card A := by rw [show (Nat.card A : ℚ) = _ from hmass]; positivity
  obtain ⟨a⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card A by exact_mod_cast hpos)).1
  obtain ⟨d,hd⟩ := diagonal_moves_into hN hl hc (a.val (closedPoint K)) x
  obtain ⟨s,α,hα⟩ := a.property
  let T : Mark K p N := ⟨hN,hl,⟨s,changeMark (secondDiagonal N d) α.val⟩⟩
  have hm := (classify_changeMark hN hl (secondDiagonal N d) α.val).trans
    (congrArg (· ≫ (diagIso hN hl d).hom) hα)
  have he : T.point = (diagIso hN hl d).hom (a.val (closedPoint K)) :=
    congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K N => m (closedPoint K)) hm
  exact ⟨T, (connectedComponent_eq (he ▸ hd)).symm⟩

#print axioms exists_mark_of_diagonalOrbit
#print axioms mass_of_diagonalOrbit
end
end IgusaTameComponents
