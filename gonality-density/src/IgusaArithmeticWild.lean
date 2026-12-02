import IgusaChartActionKernel
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The finite arithmetic action on an actual Verschiebung kernel -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry MonoidalCategory MonObj
open IgusaOrdinaryScheme IgusaChartAction

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private abbrev fieldPoint (F L : Type) [Field F] [Field L] [Algebra F L] :
    Spec (.of L) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom (algebraMap F L))

private def galoisOver (σ : L ≃ₐ[F] L) : Over.mk (fieldPoint F L) ⟶ Over.mk (fieldPoint F L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    ext x
    exact σ.commutes x)

private theorem galoisOver_one : galoisOver (F := F) (L := L) 1 = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of L)) = 𝟙 (Spec (.of L))
  exact Spec.map_id _

private theorem galoisOver_mul (σ τ : L ≃ₐ[F] L) :
    galoisOver (σ * τ) = galoisOver σ ≫ galoisOver τ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom τ.toRingHom ≫ CommRingCat.ofHom σ.toRingHom) =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom)
  exact Spec.map_comp _ _

variable (E : EllipticCurveGeom (Spec (.of F))) (p : ℕ) [Fact p.Prime]
    (hF : (p : Γ(Spec (.of F), ⊤)) = 0) (e : ℕ)

/-- The points of the actual kernel of the iterated Verschiebung. -/
abbrev VerschiebungPoints := Over.mk (fieldPoint F L) ⟶ (levelKernel E p hF e).X

/-- Arithmetic Galois action on the points of the actual Verschiebung kernel,
induced by the field automorphism on the test scheme. -/
def verschiebungGaloisAction : (L ≃ₐ[F] L) →* MulAut (VerschiebungPoints (L := L) E p hF e) where
  toFun σ :=
    { toFun := fun x ↦ galoisOver σ ≫ x
      invFun := fun x ↦ galoisOver σ⁻¹ ≫ x
      left_inv := fun x ↦ by
        change galoisOver σ⁻¹ ≫ galoisOver σ ≫ x = x
        rw [← Category.assoc, ← galoisOver_mul, inv_mul_cancel, galoisOver_one, Category.id_comp]
      right_inv := fun x ↦ by
        change galoisOver σ ≫ galoisOver σ⁻¹ ≫ x = x
        rw [← Category.assoc, ← galoisOver_mul, mul_inv_cancel, galoisOver_one, Category.id_comp]
      map_mul' := MonObj.comp_mul (galoisOver σ) }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change galoisOver (1 : L ≃ₐ[F] L) ≫ x = x
    rw [galoisOver_one, Category.id_comp]
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro x
    change galoisOver (σ * τ) ≫ x = galoisOver σ ≫ galoisOver τ ≫ x
    rw [galoisOver_mul, Category.assoc]

@[simp] theorem verschiebungGaloisAction_left (σ : L ≃ₐ[F] L)
    (x : VerschiebungPoints (L := L) E p hF e) :
    (verschiebungGaloisAction E p hF e σ x).left =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left := rfl

private theorem cyclicAutomorphism_eq_pow {G : Type} [Group G] [IsCyclic G]
    [NeZero (Nat.card G)] (f : MulAut G) (x : G) :
    f x = x ^ ((IsCyclic.mulAutMulEquiv G f : ZMod (Nat.card G)).val) := by
  let m := Nat.card G
  let E := zmodCyclicMulEquiv (G := G) inferInstance
  let a := (MulAut.congr E).symm f
  let t := (MulAutMultiplicative (ZMod m) a).toAdd
  let u := IsCyclic.mulAutMulEquiv G f
  have ht : (ZMod.AddAutEquivUnits m).symm (Additive.ofMul u) = t := by
    change (ZMod.AddAutEquivUnits m).symm (ZMod.AddAutEquivUnits m t) = t
    exact Equiv.symm_apply_apply _ _
  obtain ⟨y, rfl⟩ := E.surjective x
  apply E.symm.injective
  change a y = E.symm (E y ^ (u.val : ZMod m).val)
  rw [map_pow, MulEquiv.symm_apply_apply]
  apply Multiplicative.toAdd.injective
  change t y.toAdd = ((u.val : ZMod m).val : ℕ) • y.toAdd
  rw [← ht]
  change u.val * y.toAdd = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

private theorem cyclicAutomorphism_eq_pow_of_card {G : Type} [Group G] [IsCyclic G]
    {m : ℕ} (hm : m ≠ 0) (hcard : Nat.card G = m) (f : MulAut G) (x : G) :
    f x = x ^ ((hcard ▸ IsCyclic.mulAutMulEquiv G f : (ZMod m)ˣ).val.val) := by
  subst m
  let : NeZero (Nat.card G) := ⟨hm⟩
  exact cyclicAutomorphism_eq_pow f x

private theorem cast_unitAction_apply {A : Type} [Group A] {m n : ℕ} (h : m = n)
    (ρ : A →* (ZMod m)ˣ) (a : A) :
    (h ▸ ρ : A →* (ZMod n)ˣ) a = (h ▸ ρ a : (ZMod n)ˣ) := by
  subst n
  rfl

/-- The arithmetic Galois action expressed as units at this Igusa level. -/
def verschiebungUnitAction
    [IsCyclic (VerschiebungPoints (L := L) E p hF e)]
    (hcard : Nat.card (VerschiebungPoints (L := L) E p hF e) = p ^ e) :
    (L ≃ₐ[F] L) →* (ZMod (p ^ e))ˣ :=
  hcard ▸ ((IsCyclic.mulAutMulEquiv (VerschiebungPoints (L := L) E p hF e)).toMonoidHom.comp
    (verschiebungGaloisAction E p hF e))

section Ordinary

variable [IsSepClosed L]

private def pullbackPointsEquiv (Y : Over (Spec (.of F))) :
    (Over.mk (𝟙 (Spec (.of L))) ⟶ (Over.pullback (fieldPoint F L)).obj Y) ≃
      (Over.mk (fieldPoint F L) ⟶ Y) := by
  let a := fieldPoint F L
  let X := Over.mk (𝟙 (Spec (.of L)))
  let i : (Over.map a).obj X ≅ Over.mk a := Over.isoMk (Iso.refl _) (by simp [X])
  exact ((Over.mapPullbackAdj a).homEquiv X Y).symm.trans (Iso.homCongr i (Iso.refl Y))

private theorem card_points_eq_rank (Y : Over (Spec (.of F))) [IsFinite Y.hom] [Etale Y.hom] :
    Nat.card (Over.mk (fieldPoint F L) ⟶ Y) = Y.hom.finrank (fieldPoint F L (closedPoint L)) := by
  let a := fieldPoint F L
  let q := pullback.snd Y.hom a
  let : IsFinite q := inferInstanceAs (IsFinite (pullback.snd Y.hom a))
  let : Etale q := inferInstanceAs (Etale (pullback.snd Y.hom a))
  have h := q.natCard_eq_finrank_of_etale (closedPoint L)
  rw [Scheme.Hom.finrank_pullback_snd] at h
  exact (Nat.card_congr (pullbackPointsEquiv (L := L) Y).symm).trans h

/-- All points of an ordinary étale Verschiebung kernel are rational over
a separably closed extension, with exactly the rank of the kernel. -/
theorem card_verschiebungPoints (hOrd : IsGeometricallyOrdinary E p) :
    Nat.card (VerschiebungPoints (L := L) E p hF e) = p ^ e := by
  let Y := (levelKernel E p hF e).X
  let : IsFinite Y.hom := levelKernel_isFinite E p hF e
  let : Etale Y.hom := levelKernel_etale E p hF (step_etale_of_isGeometricallyOrdinary E p hF hOrd) e
  exact (card_points_eq_rank (L := L) Y).trans (levelKernel_finrank E p hF e _)

/-- The arithmetic generator scheme has a point over every separably closed
extension of the field of definition of an ordinary curve. -/
theorem nonempty_arithmeticGeneratorPoints (hOrd : IsGeometricallyOrdinary E p) (n : ℕ) :
    Nonempty (Over.mk (fieldPoint F L) ⟶ Over.mk (generatorStructureMap E p hF n)) := by
  let a := fieldPoint F L
  let Y := Over.mk (generatorStructureMap E p hF n)
  let facts := generatorStructureMap_of_isGeometricallyOrdinary E p hF hOrd n
  let : IsFinite Y.hom := facts.1
  let : Etale Y.hom := facts.2.1
  have hc : Nat.card (Over.mk a ⟶ Y) = (p ^ (n + 1)).totient :=
    (card_points_eq_rank (L := L) Y).trans (facts.2.2 _)
  have hn : 0 < Nat.card (Over.mk a ⟶ Y) := by
    rw [hc]
    exact Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  exact (Nat.card_pos_iff.mp hn).1
 
private theorem exists_full_order_verschiebungPoint (hOrd : IsGeometricallyOrdinary E p) (n : ℕ) :
    ∃ x : VerschiebungPoints (L := L) E p hF (n + 1), orderOf x = p ^ (n + 1) := by
  let a := fieldPoint F L
  obtain ⟨g⟩ := nonempty_arithmeticGeneratorPoints (L := L) E p hF hOrd n
  let x := g ≫ generatorIncl E p hF n
  let Ω := AlgebraicClosure L
  let u := fieldPoint L Ω
  let v : Over.mk (u ≫ a) ⟶ Over.mk a := Over.homMk u rfl
  have hfull : orderOf (v ≫ x) = p ^ (n + 1) := by
    apply (mem_generatorOpen_iff_orderOf E p hF (step_etale_of_isGeometricallyOrdinary E p hF hOrd)
      (u ≫ a) n (v ≫ x)).mp
    let z : generatorOpen E p hF n := g.left (u (closedPoint Ω))
    change z.val ∈ generatorOpen E p hF n
    exact z.property
  have hdiv : orderOf (v ≫ x) ∣ orderOf x := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [← MonObj.comp_pow, pow_orderOf_eq_one, MonObj.comp_one]
  rw [hfull] at hdiv
  exact ⟨x, Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr (kernel_point_pow_eq_one E p hF _ x)) hdiv⟩

/-- The arithmetic kernel of iterated Verschiebung is cyclic over the separable closure. -/
theorem isCyclic_verschiebungPoints (hOrd : IsGeometricallyOrdinary E p) :
    IsCyclic (VerschiebungPoints (L := L) E p hF e) := by
  let : Finite (VerschiebungPoints (L := L) E p hF e) := Nat.finite_of_card_ne_zero (by
    rw [card_verschiebungPoints E p hF e hOrd]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  cases e with
  | zero =>
    apply isCyclic_of_orderOf_eq_card (1 : VerschiebungPoints (L := L) E p hF 0)
    rw [orderOf_one, card_verschiebungPoints E p hF 0 hOrd, pow_zero]
  | succ n =>
    obtain ⟨x, hx⟩ := exists_full_order_verschiebungPoint (L := L) E p hF hOrd n
    exact isCyclic_of_orderOf_eq_card x (hx.trans (card_verschiebungPoints E p hF (n + 1) hOrd).symm)

/-- The finite characteristic-p factor of the arithmetic elliptic Galois representation. -/
def ordinaryVerschiebungAction (hOrd : IsGeometricallyOrdinary E p) :
    (L ≃ₐ[F] L) →* (ZMod (p ^ e))ˣ :=
  let : IsCyclic (VerschiebungPoints (L := L) E p hF e) :=
    isCyclic_verschiebungPoints E p hF e hOrd
  verschiebungUnitAction E p hF e (card_verschiebungPoints E p hF e hOrd)

/-- The arithmetic action on an actual kernel point is the same scalar action
used on the finite Igusa chart. -/
theorem ordinaryVerschiebungAction_apply (hOrd : IsGeometricallyOrdinary E p)
    (σ : L ≃ₐ[F] L) (x : VerschiebungPoints (L := L) E p hF e) :
    verschiebungGaloisAction E p hF e σ x =
      x ≫ (kernelUnits E p hF e (ordinaryVerschiebungAction E p hF e hOrd σ)).asIso.hom := by
  let : IsCyclic (VerschiebungPoints (L := L) E p hF e) :=
    isCyclic_verschiebungPoints E p hF e hOrd
  rw [kernelUnits_hom, comp_kernelPower]
  let f := verschiebungGaloisAction E p hF e σ
  have hcard := card_verschiebungPoints (L := L) E p hF e hOrd
  have he : ordinaryVerschiebungAction E p hF e hOrd σ =
      (hcard ▸ IsCyclic.mulAutMulEquiv (VerschiebungPoints (L := L) E p hF e) f) := by
    exact cast_unitAction_apply hcard _ σ
  rw [he]
  exact cyclicAutomorphism_eq_pow_of_card (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hcard f x

private theorem forget_points_surjective (hOrd : IsGeometricallyOrdinary E p) (e : ℕ) :
    Function.Surjective fun y : VerschiebungPoints (L := L) E p hF (e + 1) ↦
      y ≫ (forget E p hF e).hom.hom := by
  intro x
  let f := (forget E p hF e).hom.hom
  let q := pullback.snd f.left x.left
  let : Etale f.left := forget_etale E p hF (step_etale_of_isGeometricallyOrdinary E p hF hOrd) e
  let : IsFinite q := inferInstanceAs (IsFinite (pullback.snd f.left x.left))
  let : Etale q := inferInstanceAs (Etale (pullback.snd f.left x.left))
  have hc := q.natCard_eq_finrank_of_etale (closedPoint L)
  rw [Scheme.Hom.finrank_pullback_snd, forget_finrank E p hF e] at hc
  obtain ⟨y⟩ := (Nat.card_pos_iff.mp (hc.symm ▸ (Fact.out : p.Prime).pos)).1
  let u := y.left ≫ pullback.fst f.left x.left
  have hu : u ≫ f.left = x.left := by
    change (y.left ≫ pullback.fst f.left x.left) ≫ f.left = x.left
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hy : y.left ≫ q = 𝟙 _ := Over.w y
    rw [hy, Category.id_comp]
  refine ⟨Over.homMk u ?_, Over.OverMorphism.ext hu⟩
  rw [← Over.w f, ← Category.assoc, hu, Over.w x]

set_option maxHeartbeats 850000 in
/-- At successive positive Igusa levels the actual arithmetic characters agree
under reduction of the units. -/
theorem ordinaryVerschiebungAction_transition (hOrd : IsGeometricallyOrdinary E p)
    (n : ℕ) (σ : L ≃ₐ[F] L) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1)))
      (ordinaryVerschiebungAction E p hF (n + 2) hOrd σ) =
    ordinaryVerschiebungAction E p hF (n + 1) hOrd σ := by
  obtain ⟨x, hx⟩ := exists_full_order_verschiebungPoint (L := L) E p hF hOrd n
  obtain ⟨y, hy⟩ := forget_points_surjective E p hF hOrd (n + 1) x
  let f := (forget E p hF (n + 1)).hom.hom
  have h : (verschiebungGaloisAction E p hF (n + 2) σ y) ≫ f =
      verschiebungGaloisAction E p hF (n + 1) σ (y ≫ f) :=
    Category.assoc (galoisOver σ) y f
  change y ≫ f = x at hy
  rw [ordinaryVerschiebungAction_apply E p hF (n + 2) hOrd σ y,
    ordinaryVerschiebungAction_apply E p hF (n + 1) hOrd σ (y ≫ f),
    Category.assoc, kernelUnits_forget, ← Category.assoc, hy] at h
  exact unit_eq_of_same_generator E p hF (n + 1) x hx _ _ h

end Ordinary

#print axioms verschiebungGaloisAction_left
#print axioms verschiebungUnitAction
#print axioms card_verschiebungPoints
#print axioms nonempty_arithmeticGeneratorPoints
#print axioms isCyclic_verschiebungPoints
#print axioms ordinaryVerschiebungAction
#print axioms ordinaryVerschiebungAction_apply
#print axioms ordinaryVerschiebungAction_transition

end
end IgusaArithmetic
