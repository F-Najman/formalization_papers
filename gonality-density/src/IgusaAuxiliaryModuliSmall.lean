import IgusaAuxiliaryTameOrbit
import IgusaAuxiliaryLevelGroup

/-! # The geometric moduli classes at tame levels one and two

A fine auxiliary marking can be chosen on any given connected component above a small
marking. Two choices give the same small-level isomorphism class precisely when their
classifying points differ by the determinant-one congruence kernel.
-/

open AlgebraicGeometry CategoryTheory Opposite TauCeti TauCeti.AlgebraicGeometry ModuliProblem
open IgusaAuxiliaryTameOrbit IgusaAuxiliaryModuli IgusaPrincipalMass IgusaTameAction
open IgusaTameComponents IgusaGonality IgusaFullLevelUniversal IsLocalRing
open MonoidalCategory MonObj
open scoped MatrixGroups

namespace IgusaAuxiliaryModuli

noncomputable section

open Matrix

variable {K : Type} [Field K] [IsAlgClosed K] {p N M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero N] [NeZero M] (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)

private abbrev S := Spec (.of K)
private abbrev overField (E : EllipticCurveGeom (S (K := K))) : EllObj (S (K := K)) :=
  EllObj.mk _ (𝟙 _) E

private abbrev Marks (E : EllipticCurveGeom (S (K := K))) (d : ℕ) [NeZero d] :=
  (gamma (S (K := K)) d).obj (op (overField E))

omit [NeZero N] in
private lemma units_subsingleton (hsmall : N = 1 ∨ N = 2) : Subsingleton (ZMod N)ˣ := by
  rcases hsmall with rfl | rfl
  · infer_instance
  · refine ⟨fun a b ↦ ?_⟩
    have hu (z : (ZMod 2)ˣ) : (z : ZMod 2) = 1 := by
      have hh := z.ne_zero
      generalize hz : (z : ZMod 2) = t at hh ⊢
      fin_cases t <;> first | exact (hh rfl).elim | rfl
    exact Units.ext ((hu a).trans (hu b).symm)

omit [NeZero N] [NeZero M] in
private theorem reduce_secondDiagonal (hsmall : N = 1 ∨ N = 2) (d : (ZMod M)ˣ) :
    reduceGL hNM (secondDiagonal M d) = 1 := by
  let := units_subsingleton hsmall
  have hd : Units.map (ZMod.castHom hNM (ZMod N)).toMonoidHom d = 1 := Subsingleton.elim _ _
  have hval : ZMod.castHom hNM (ZMod N) (d : ZMod M) = 1 :=
    congrArg (fun u : (ZMod N)ˣ ↦ (u : ZMod N)) hd
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  change ZMod.castHom hNM (ZMod N) (TauCeti.diagGL ![(1 : (ZMod M)ˣ), d] i j) = _
  have hOne : (ZMod.cast (1 : ZMod M) : ZMod N) = 1 := by
    exact map_one (ZMod.castHom hNM (ZMod N))
  have hdCast : (ZMod.cast (d : ZMod M) : ZMod N) = 1 := hval
  fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply, hOne, hdCast]

omit [NeZero N] [NeZero M] in
private theorem exists_sl_lift (hsmall : N = 1 ∨ N = 2) (g : GL (Fin 2) (ZMod N)) :
    ∃ a : SL(2, ZMod M), reduceGL hNM (SpecialLinearGroup.toGL a) = g := by
  let := units_subsingleton hsmall
  have hdet : GeneralLinearGroup.det g = 1 := Subsingleton.elim _ _
  have hg : g ∈ (SpecialLinearGroup.toGL : SL(2, ZMod N) →* GL (Fin 2) (ZMod N)).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact MonoidHom.mem_ker.mpr hdet
  obtain ⟨b, hb⟩ := hg
  obtain ⟨a, ha⟩ := tameReduction_surjective 2 0 hNM (1, b)
  refine ⟨a.2, ?_⟩
  have he := congrArg Prod.snd ha
  change SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) a.2 = b at he
  rw [← SpecialLinearGroup.toGL_map, he, hb]

variable (h4M : 4 ≤ M)
private abbrev h3M : 3 ≤ M := (by decide : 3 ≤ 4).trans h4M
private abbrev restrictMark {E : EllipticCurveGeom (S (K := K))} (α : Marks E M) : Marks E N :=
  (restrictLevel hNM hN hM).app _ α

include p h4M in
/-- Each low-level marking on an elliptic curve over the algebraically closed field extends
to a full marking with classifying point on the chosen geometric component. -/
theorem small_level_lift_in_component (hsmall : N = 1 ∨ N = 2) (x : fullLevelScheme K M)
    (E : EllipticCurveGeom (S (K := K))) (β : Marks E N) :
    ∃ α : Marks E M, restrictMark hNM hN hM α = β ∧
      classifyFullLevel α (closedPoint K) ∈ connectedComponent x := by
  obtain ⟨φ, hφ⟩ := E.exists_isFiberwiseInjective hM
  let α : Marks E M := (gammaNaiveToGamma (S (K := K)) M).app _
    ((naiveLevelEquiv (overField E)).symm ⟨φ, hφ⟩)
  obtain ⟨g, hg⟩ := exists_changeMark hN (𝟙 (S (K := K))) E
    (restrictMark hNM hN hM α) β
  obtain ⟨a, ha⟩ := exists_sl_lift hNM hsmall g
  let α' := changeMark (SpecialLinearGroup.toGL a) α
  have hα : restrictMark hNM hN hM α' = β := by
    change (restrictLevel hNM hN hM).app _ (changeMark (SpecialLinearGroup.toGL a) α) = β
    rw [restrictLevel_changeMark, ha]
    exact hg
  obtain ⟨c, hc⟩ := IgusaAllTame.exists_diagonalOrbit (p := p) hM h4M
  obtain ⟨d, hd⟩ := diagonal_moves_into hM (h3M h4M) hc
    (classifyFullLevel α' (closedPoint K)) x
  refine ⟨changeMark (secondDiagonal M d) α', ?_, ?_⟩
  · change (restrictLevel hNM hN hM).app _ (changeMark (secondDiagonal M d) α') = β
    rw [restrictLevel_changeMark, reduce_secondDiagonal hNM hsmall, changeMark_one]
    exact hα
  · have he := classify_changeMark hM (h3M h4M) (secondDiagonal M d) α'
    rw [he]
    exact hd

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
include p h4M in
/-- For any additional elliptic decoration, restriction to the small level preserves exactly
its actual isomorphism classes after dividing out the determinant-one congruence kernel.
The decoration is pulled back along the same elliptic isomorphism as the retained marking. -/
theorem low_iso_iff_decorated_orbit (x : fullLevelScheme K M)
    {E F : EllipticCurveGeom (S (K := K))} (α : Marks E M) (β : Marks F M)
    (hα : classifyFullLevel α (closedPoint K) ∈ connectedComponent x)
    (hβ : classifyFullLevel β (closedPoint K) ∈ connectedComponent x)
    (D : ModuliProblem (S (K := K))) (δ : D.obj (op (overField E))) (ε : D.obj (op (overField F))) :
    (∃ σ : overField E ⟶ overField F, σ.base = 𝟙 _ ∧ D.map σ.op ε = δ ∧
      (gamma (S (K := K)) N).map σ.op (restrictMark hNM hN hM β) = restrictMark hNM hN hM α) ↔
    (∃ (g : SL(2, ZMod M)) (σ : overField E ⟶ overField F),
      SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) g = 1 ∧
      σ.base = 𝟙 _ ∧ D.map σ.op ε = δ ∧
      (gamma (S (K := K)) M).map σ.op β =
        changeMark (SpecialLinearGroup.toGL g) α) := by
  let r := restrictLevel hNM hN hM
  constructor
  · rintro ⟨σ, hσ, hD, hs⟩
    let β' : Marks E M := (gamma (S (K := K)) M).map σ.op β
    have hβ' : classifyFullLevel β' = classifyFullLevel β := by
      dsimp only [β']
      rw [classifyFullLevel_map, hσ]
      exact Category.id_comp _
    obtain ⟨g, hg⟩ := exists_changeMark hM (𝟙 (S (K := K))) E α β'
    have hret : r.app (op (overField E)) β' = r.app (op (overField E)) α := by
      change r.app (op (overField E)) ((gamma (S (K := K)) M).map σ.op β) =
        r.app (op (overField E)) α
      rw [restrictLevel_map hNM hN hM σ β]
      exact hs
    have hred : reduceGL hNM g = 1 := by
      rw [← hg, restrictLevel_changeMark] at hret
      exact eq_one_of_changeMark_eq_self hN (𝟙 (S (K := K))) E (r.app _ α) _ hret
    have hdet : GeneralLinearGroup.det g = 1 := by
      apply det_eq_one_of_same_component (p := p) hM h4M (classifyFullLevel α (closedPoint K))
      have hp : (schemeIso hM (h3M h4M) g).hom (classifyFullLevel α (closedPoint K)) =
          classifyFullLevel β (closedPoint K) := congrArg (fun f : S (K := K) ⟶ fullLevelScheme K M ↦ f (closedPoint K))
        ((classify_changeMark hM (h3M h4M) g α).symm.trans ((congrArg classifyFullLevel hg).trans hβ'))
      have hx : (schemeIso hM (h3M h4M) g).hom (classifyFullLevel α (closedPoint K)) ∈
          connectedComponent x := hp.symm ▸ hβ
      exact (connectedComponent_eq hα) ▸ hx
    have hg' : g ∈ (SpecialLinearGroup.toGL : SL(2, ZMod M) →* GL (Fin 2) (ZMod M)).range := by
      rw [SpecialLinearGroup.range_toGL_eq_ker_det]
      exact MonoidHom.mem_ker.mpr hdet
    obtain ⟨a, ha⟩ := hg'
    refine ⟨a, σ, ?_, hσ, hD, ?_⟩
    · apply SpecialLinearGroup.toGL_injective
      rw [SpecialLinearGroup.toGL_map, ha, map_one]
      exact hred
    · rw [ha, hg]
  · rintro ⟨g, σ, hker, hσ, hD, hmark⟩
    refine ⟨σ, hσ, hD, ?_⟩
    have hg : reduceGL hNM (SpecialLinearGroup.toGL g) = 1 := by
      rw [← SpecialLinearGroup.toGL_map, hker, map_one]
    change (gamma (S (K := K)) N).map σ.op (r.app _ β) = r.app _ α
    rw [← restrictLevel_map hNM hN hM σ β, hmark, restrictLevel_changeMark, hg, changeMark_one]

#print axioms small_level_lift_in_component
#print axioms low_iso_iff_decorated_orbit

end
end IgusaAuxiliaryModuli
