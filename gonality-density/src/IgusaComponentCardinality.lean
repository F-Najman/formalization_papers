import IgusaTameDiagonalMass

/-! # Exact supersingular counts from the cardinality of the component orbit -/

open AlgebraicGeometry CategoryTheory Opposite IsLocalRing TauCeti TauCeti.AlgebraicGeometry
open IgusaTameAction IgusaPrincipalMass IgusaMarkedTower NajmanSupersingular
open scoped MatrixGroups

namespace IgusaTameComponents
noncomputable section

variable {K : Type} [Field K] {N : ℕ} [NeZero N]
  (hN : (N : K) ≠ 0) (hl : 3 ≤ N)

private abbrev X := fullLevelScheme K N

/-- The diagonal orbit of any point enumerates the connected components once when
there are at least as many components as units modulo the tame level. -/
theorem diagonal_componentOrbit_bijective {c : X (K := K) (N := N)}
    (hc : DiagonalOrbit hN hl c)
    (hcomp : N.totient ≤ Nat.card (ConnectedComponents (X (K := K) (N := N))))
    (x : X (K := K) (N := N)) :
    Function.Bijective (fun d : (ZMod N)ˣ => ConnectedComponents.mk ((diagIso hN hl d).hom x)) := by
  apply Function.Surjective.bijective_of_nat_card_le
  · intro y
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe y
    obtain ⟨d, hd⟩ := diagonal_moves_into hN hl hc x z
    exact ⟨d, ConnectedComponents.coe_eq_coe'.mpr hd⟩
  · simpa only [Nat.card_eq_fintype_card (α := (ZMod N)ˣ), ZMod.card_units_eq_totient] using hcomp

variable [IsAlgClosed K] [DecidableEq K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
set_option backward.isDefEq.respectTransparency false in
/-- Every marked supersingular center is a diagonal translate of a center with
one prescribed primitive Weil pairing. -/
theorem exists_diagonal_image_of_fixedPairing (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) (s : SupersingularModel K p)
    (α : MarkingOf N s) :
    ∃ (d : (ZMod N)ˣ) (a : SupersingularPoints K p N hN ζ),
      (diagIso hN hl d).hom (a.val (closedPoint K)) =
        classifyFullLevel (X := weierstrassEllObj s.equation) α (closedPoint K) := by
  obtain ⟨b⟩ := nonempty_weilBases s.equation N hN ζ hζ
  let e : MarkingOf N s ≃ Module.Basis (Fin 2) (ZMod N)
      (AddSubgroup.torsionBy s.equation.toAffine.Point (N : ℤ)) :=
    fullLevelEquivBasis s.equation N hN
  let β := e.symm b.val
  have hb : e β = b.val := e.apply_symm_apply _
  have hβ : fullLevelWeilPairing s.equation N hN β = ζ := by
    change Isogeny.weilPairingBilin s.equation N hN (e β 0) (e β 1) = ζ
    rw [hb]
    exact b.property
  obtain ⟨g, hg⟩ := (basisMatrixEquiv (e β)).surjective (e α)
  have he : changeMark g β = α := e.injective (by
    calc
      e (changeMark g β) = basisMatrixEquiv (e β) g := basis_changeMark s.equation hN g β
      _ = e α := hg)
  let d := Matrix.GeneralLinearGroup.det g
  let γ : MarkingOf N s := changeMark (secondDiagonal N d⁻¹) α
  have haPair : fullLevelWeilPairing s.equation N hN α = (↑d : ZMod N) • ζ := by
    have hh := pairing_changeMark s.equation hN g β
    exact (congrArg (fun δ : MarkingOf N s => fullLevelWeilPairing s.equation N hN δ)
      he.symm).trans (hh.trans (congrArg ((↑d : ZMod N) • ·) hβ))
  have hγ : fullLevelWeilPairing s.equation N hN γ = ζ := by
    calc
      fullLevelWeilPairing s.equation N hN γ =
          (↑(Matrix.GeneralLinearGroup.det (secondDiagonal N d⁻¹)) : ZMod N) •
            fullLevelWeilPairing s.equation N hN α :=
        pairing_changeMark s.equation hN (secondDiagonal N d⁻¹) α
      _ = ζ := by
        rw [det_secondDiagonal, haPair]
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  let a : SupersingularPoints K p N hN ζ := ⟨classifyFullLevel γ, s, ⟨γ, hγ⟩, rfl⟩
  refine ⟨d, a, ?_⟩
  have hm : (diagIso hN hl d⁻¹).hom ≫ (diagIso hN hl d).hom = 𝟙 _ := by
    change (schemeIso hN hl (secondDiagonal N d⁻¹)).hom ≫
      (schemeIso hN hl (secondDiagonal N d)).hom = 𝟙 _
    rw [← schemeIso_mul, ← map_mul, inv_mul_cancel, map_one, schemeIso_one]
  have ha : a.val ≫ (diagIso hN hl d).hom = classifyFullLevel α := by
    change classifyFullLevel γ ≫ _ = _
    change classifyFullLevel (changeMark (secondDiagonal N d⁻¹) α) ≫ _ = _
    rw [classify_changeMark hN hl (secondDiagonal N d⁻¹) α, Category.assoc, hm, Category.comp_id]
  exact congrArg (fun f : Spec (.of K) ⟶ X => f (closedPoint K)) ha

variable {hN hl}

/-- Each fixed-pairing point has exactly one diagonal translate on the chosen
component. In particular its supersingular points realize the full mass formula. -/
def componentSupersingularEquiv (T : Mark K p N) {c : X (K := K) (N := N)}
    (hc : DiagonalOrbit T.tame T.fine c)
    (hcomp : N.totient ≤ Nat.card (ConnectedComponents (X (K := K) (N := N))))
    (ζ : Additive (rootsOfUnity N K)) (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    SupersingularPoints K p N T.tame ζ ≃ T.SupersingularPointsOn := by
  let A := SupersingularPoints K p N T.tame ζ
  have chooseD (a : A) :=
    diagonal_moves_into T.tame T.fine hc (a.val (closedPoint K)) T.point
  let d (a : A) := (chooseD a).choose
  let f (a : A) : T.SupersingularPointsOn :=
    ⟨(diagIso T.tame T.fine (d a)).hom (a.val (closedPoint K)), by
      rw [← SetLike.mem_coe, IgusaFullLevelUniversal.componentOpen_coe]
      exact (chooseD a).choose_spec, by
      obtain ⟨s, α, hα⟩ := a.property
      refine ⟨s, changeMark (secondDiagonal N (d a)) α.val, ?_⟩
      have hh := (classify_changeMark T.tame T.fine (secondDiagonal N (d a)) α.val).trans
        (congrArg (· ≫ (diagIso T.tame T.fine (d a)).hom) hα)
      exact congrArg (fun m : Spec (.of K) ⟶ fullLevelScheme K N => m (closedPoint K)) hh⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    exact diagonal_center_injective T.tame T.fine ζ hζ a b (d a) (d b) (congrArg Subtype.val he)
  · intro y
    obtain ⟨s, α, hα⟩ := y.property.2
    obtain ⟨u, a, hu⟩ := exists_diagonal_image_of_fixedPairing T.tame T.fine ζ hζ s α
    have hu' := hu.trans hα
    have hy : y.val ∈ connectedComponent T.point := by
      have hy := y.property.1
      rwa [← SetLike.mem_coe, IgusaFullLevelUniversal.componentOpen_coe] at hy
    have hu'' := ConnectedComponents.coe_eq_coe'.mpr (hu' ▸ hy :
      (diagIso T.tame T.fine u).hom (a.val (closedPoint K)) ∈ connectedComponent T.point)
    have hd := ConnectedComponents.coe_eq_coe'.mpr (chooseD a).choose_spec
    have he := (diagonal_componentOrbit_bijective T.tame T.fine hc hcomp (a.val (closedPoint K))).1
      (hd.trans hu''.symm)
    change d a = u at he
    exact ⟨a, Subtype.ext ((congrArg (fun v => (diagIso T.tame T.fine v).hom
      (a.val (closedPoint K))) he).trans hu')⟩

theorem count_eq_of_diagonalOrbit (T : Mark K p N) {c : X (K := K) (N := N)}
    (hc : DiagonalOrbit T.tame T.fine c)
    (hcomp : N.totient ≤ Nat.card (ConnectedComponents (X (K := K) (N := N)))) :
    12 * T.supersingularCount = (p - 1) * IgusaGonality.principalIndex N := by
  have := NeZero.mk T.tame
  obtain ⟨u, hu⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let ζ := Additive.ofMul hu.toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N := IsPrimitiveRoot.coe_units_iff.mp (by
    change IsPrimitiveRoot (((hu.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hu.val_toRootsOfUnity_coe])
  have he := Nat.card_congr (componentSupersingularEquiv T hc hcomp ζ hζ)
  have hr := card_supersingularPoints (Fact.out : p.Prime) T.fine T.tame ζ hζ
  have hh := (eq_div_iff (by decide : (12 : ℚ) ≠ 0)).mp hr
  rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)] at hh
  rw [Nat.mul_comm, IgusaMarkedTower.Mark.supersingularCount, ← he]
  exact_mod_cast hh

theorem supersingularCount_eq_of_diagonalOrbit (T : Mark K p N) {c : X (K := K) (N := N)}
    (hc : DiagonalOrbit T.tame T.fine c)
    (hcomp : N.totient ≤ Nat.card (ConnectedComponents (X (K := K) (N := N)))) :
    T.supersingularCount = (p - 1) * IgusaGonality.principalIndex N / 12 := by
  rw [← count_eq_of_diagonalOrbit T hc hcomp, Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]

#print axioms count_eq_of_diagonalOrbit
end
end IgusaTameComponents
