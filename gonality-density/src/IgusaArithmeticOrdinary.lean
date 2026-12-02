import IgusaPrincipalMassEichler
import IgusaOrdinaryFiber
import IgusaOrdinaryScheme

/-! # A transcendental j-invariant gives an ordinary elliptic curve -/

open TauCeti WeierstrassCurve IgusaPrincipalMass Polynomial
open AlgebraicGeometry CategoryTheory IsLocalRing MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry IgusaOrdinaryScheme
open scoped WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Frobenius

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private def frobeniusSupersingular (j : SupersingularJ K p) : SupersingularJ K p := by
  let W := j.property.choose
  have hW : W.equation.j = j.val := j.property.choose_spec
  let f := frobenius K p
  letI : Algebra K K := f.toAlgebra
  have hs : (W.equation.map f).IsSupersingular p :=
    (W.equation.isSupersingular_baseChange_iff K).mpr W.supersingular
  let W' : SupersingularModel K p := ⟨W.equation.map f, inferInstance, hs⟩
  refine ⟨j.val ^ p, W', ?_⟩
  change (W.equation.map f).j = j.val ^ p
  rw [W.equation.map_j f, hW]
  rfl

private theorem frobeniusSupersingular_iterate (j : SupersingularJ K p) (n : ℕ) :
    ((frobeniusSupersingular^[n]) j).val = j.val ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    change (((frobeniusSupersingular^[n]) j).val) ^ p = _
    rw [ih]

end Frobenius

/-- A nonisotrivial elliptic Weierstrass curve in characteristic p is ordinary.
Over an algebraic closure, a supersingular j-value has a finite Frobenius orbit. -/
theorem isOrdinary_of_transcendental_j {k F : Type} [Field k] [Field F] [Algebra k F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (E : WeierstrassCurve F) [E.IsElliptic]
    (hj : Transcendental k E.j) : E.IsOrdinary p := by
  by_cases hp2 : p = 2
  · subst p
    apply E.isOrdinary_iff_j_ne_zero_of_char_two.mpr
    intro h
    exact hj (h ▸ isAlgebraic_zero)
  by_cases hp3 : p = 3
  · subst p
    apply E.isOrdinary_iff_j_ne_zero_of_char_three.mpr
    intro h
    exact hj (h ▸ isAlgebraic_zero)
  rw [← not_isSupersingular]
  intro hs
  let Ω := AlgebraicClosure F
  let E' := E⁄Ω
  have h2 : (2 : Ω) ≠ 0 := by
    change ((2 : ℕ) : Ω) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact fun h ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  have h3 : (3 : Ω) ≠ 0 := by
    change ((3 : ℕ) : Ω) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff Ω p]
    exact fun h ↦ hp3 ((Nat.dvd_prime Nat.prime_three).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  obtain ⟨m, hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  let : Finite (SupersingularJ Ω p) := finite_supersingularJ_of_deuring (m := m) (by omega) h2 h3
  let j : SupersingularJ Ω p := ⟨E'.j, ⟨⟨E', inferInstance,
    (E.isSupersingular_baseChange_iff Ω).mpr hs⟩, rfl⟩⟩
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (frobeniusSupersingular^[n]) j)
  have he' := congrArg Subtype.val he
  rw [frobeniusSupersingular_iterate, frobeniusSupersingular_iterate] at he'
  have hj' : Transcendental k j.val := by
    change Transcendental k (E.map (algebraMap F Ω)).j
    rw [E.map_j]
    exact (transcendental_algebraMap_iff (algebraMap F Ω).injective).mpr hj
  apply hj'
  refine ⟨X ^ p ^ a - X ^ p ^ b, ?_, ?_⟩
  · intro h
    apply hab
    apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
    exact by simpa only [natDegree_X_pow] using congrArg natDegree (sub_eq_zero.mp h)
  · simp [he']

private def pointsEquivOfPullback {S S' X Y : Scheme} {a : S' ⟶ S} {g : X ⟶ Y}
    {f : Y ⟶ S} {f' : X ⟶ S'} (h : IsPullback g f' f a) :
    (Over.mk a ⟶ Over.mk f) ≃ (Over.mk (𝟙 S') ⟶ Over.mk f') where
  toFun x := Over.homMk (h.lift x.left (𝟙 _) (by simpa using Over.w x)) (h.lift_snd _ _ _)
  invFun x := Over.homMk (x.left ≫ g) (by
    change (x.left ≫ g) ≫ f = a
    rw [Category.assoc, h.w, ← Category.assoc]
    exact congrArg (· ≫ a) (Over.w x) |>.trans (Category.id_comp a))
  left_inv x := Over.OverMorphism.ext (h.lift_fst _ _ _)
  right_inv x := by
    apply Over.OverMorphism.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans (Over.w x).symm

/-- The nonisotriviality hypothesis supplies geometric ordinarity for the
scheme attached to the given Weierstrass equation. -/
theorem isGeometricallyOrdinary_of_transcendental_j {k F : Type} [Field k] [Field F] [Algebra k F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (E : WeierstrassCurve F) [E.IsElliptic]
    (hj : Transcendental k E.j) : IsGeometricallyOrdinary E.toEllipticCurveGeom p := by
  intro s
  classical
  let Ω := AlgebraicClosure ((Spec (.of F)).residueField s)
  let a := (Spec (.of F)).fromSpecAlgebraicClosure s
  let φ : F →+* Ω := (Spec.preimage a).hom
  let : Algebra F Ω := φ.toAlgebra
  have ha : Spec.map (CommRingCat.ofHom φ) = a := Spec.map_preimage a
  change Nat.card (Over.mk a ⟶ (E.toEllipticCurveGeom.torsion p).X) = p
  rw [← ha]
  let g := E.isPullback_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  let z := E.zero_toEllipticCurveGeomIso_hom_projModelBaseChange φ
  let h := EllipticCurveGeom.isPullback_torsionMap (n := (p : ℤ)) g z
  let E' := E.map φ
  let : CharP Ω p := charP_of_injective_algebraMap φ.injective p
  have hE' : E'.IsOrdinary p :=
    (E.isOrdinary_baseChange_iff Ω).mpr (isOrdinary_of_transcendental_j E hj)
  have hc : Nat.card (AddSubgroup.torsionBy E'.toAffine.Point (p : ℤ)) = p := by
    simpa only [pow_one] using IgusaOrdinaryFiber.card_torsion_of_ordinary p E'
      (e := 1) one_ne_zero (Fact.out : p.Prime) hE'
  let q := E'.toEllipticCurveGeomTorsionPointsMulEquiv (p : ℤ)
  exact (Nat.card_congr (pointsEquivOfPullback h)).trans
    ((Nat.card_congr (q.toEquiv.trans Multiplicative.toAdd)).trans hc)

#print axioms isOrdinary_of_transcendental_j
#print axioms isGeometricallyOrdinary_of_transcendental_j

end
end IgusaArithmetic
