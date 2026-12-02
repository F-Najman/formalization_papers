import IgusaOrdinaryScheme
import IgusaOrdinaryCongruence
import TauCeti.FieldTheory.FunctionField.Different.Hilbert

/-!
# Frobenius after the actual Igusa forgetting map

The map from twist r + 1 to twist one is the composite of the Verschiebungs.
Composing on the other side with the r forward Frobenius maps is multiplication
by p^r on points of twist r + 1.
-/

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry MonoidalCategory MonObj
open IgusaOrdinaryScheme

universe u

namespace IgusaFormalDisplacement

noncomputable section

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0)

/-- The forward relative Frobenius maps from twist one to twist r + 1. -/
def frobeniusTail : (r : ℕ) →
    (twist E p hS 1).toCommGrp ⟶ (twist E p hS (r + 1)).toCommGrp
  | 0 => 𝟙 _
  | r + 1 => frobeniusTail r ≫ (twist E p hS (r + 1)).relativeFrobenius p hS

/-- On points in any test scheme over the base, forgetting down to twist one and then
applying the forward relative Frobenius maps is multiplication by p^r. -/
theorem point_comp_tail_comp_frobeniusTail {Z : Over S} (r : ℕ)
    (x : Z ⟶ Over.mk (twist E p hS (r + 1)).structureMap) :
    (x ≫ (tail E p hS r).hom.hom.hom) ≫ (frobeniusTail E p hS r).hom.hom.hom =
      x ^ (p ^ r) := by
  induction r with
  | zero =>
    change (x ≫ 𝟙 _) ≫ 𝟙 _ = x ^ (p ^ 0)
    rw [Category.comp_id, Category.comp_id, pow_zero, pow_one]
  | succ r ih =>
    let T := twist E p hS (r + 1)
    let T' := T.baseChange (S.frobenius p hS)
    change (Z ⟶ Over.mk T'.structureMap) at x
    let T₀ := twist E p hS 1
    let V : Over.mk T'.structureMap ⟶ Over.mk T.structureMap :=
      (step E p hS (r + 1)).hom.hom.hom
    let F : Over.mk T.structureMap ⟶ Over.mk T'.structureMap :=
      (T.relativeFrobenius p hS).hom.hom.hom
    let D : Over.mk T.structureMap ⟶ Over.mk T₀.structureMap :=
      (tail E p hS r).hom.hom.hom
    let C : Over.mk T₀.structureMap ⟶ Over.mk T.structureMap :=
      (frobeniusTail E p hS r).hom.hom.hom
    let y : Z ⟶ Over.mk T.structureMap := x ≫ V
    have hVF : V ≫ F = T'.mulBy p := by
      have h := congrArg (fun f : T'.toCommGrp ⟶ T'.toCommGrp ↦ f.hom.hom.hom)
        (T.verschiebung_relativeFrobenius p hS)
      change V ≫ F = _ at h
      simpa using h
    have hpow : y ≫ F = x ^ p := by
      change ((x ≫ V) ≫ F) = _
      rw [Category.assoc, hVF, T'.comp_mulBy, zpow_natCast]
    have hmap : ((y ^ (p ^ r)) ≫ F) = (y ≫ F) ^ (p ^ r) := by
      change (IsMonHom.monoidHom F Z) (y ^ (p ^ r)) =
        ((IsMonHom.monoidHom F Z) y) ^ (p ^ r)
      exact map_pow _ _ _
    change (x ≫ (V ≫ D)) ≫ (C ≫ F) = x ^ (p ^ (r + 1))
    calc
      _ = ((y ≫ D) ≫ C) ≫ F := by simp [y, Category.assoc]
      _ = (y ^ (p ^ r)) ≫ F := congrArg (· ≫ F) (ih y)
      _ = (y ≫ F) ^ (p ^ r) := hmap
      _ = x ^ (p ^ (r + 1)) := by rw [hpow, pow_succ', pow_mul]

/-- The iterated forward relative Frobenius has degree p^r. -/
theorem frobeniusTail_isogenyOfDegree (r : ℕ) :
    GroupScheme.IsogenyOfDegree (frobeniusTail E p hS r).hom (p ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact GroupScheme.isogenyOfDegree_one_iff.mpr (by change IsIso (𝟙 _); infer_instance)
  | succ r ih =>
    rw [pow_succ]
    exact ih.comp ((twist E p hS (r + 1)).isogenyOfDegree_relativeFrobenius p hS)

local instance tail_isFinite (r : ℕ) : IsFinite (tail E p hS r).hom.hom.hom.left :=
  (tail_isogenyOfDegree E p hS r).isIsogeny.isFinite

local instance frobeniusTail_isFinite (r : ℕ) :
    IsFinite (frobeniusTail E p hS r).hom.hom.hom.left :=
  (frobeniusTail_isogenyOfDegree E p hS r).isIsogeny.isFinite

/-- The actual map forgetting the upper r Igusa levels is the scheme
factorisation dual of the forward relative Frobenius. -/
theorem tail_eq_factorisationDual_frobeniusTail (r : ℕ) :
    tail E p hS r = GroupScheme.factorisationDual (frobeniusTail E p hS r)
      (frobeniusTail_isogenyOfDegree E p hS r) := by
  have hcomp : tail E p hS r ≫ frobeniusTail E p hS r =
      ((p ^ r : ℕ) : End (twist E p hS (r + 1)).toCommGrp).asHom := by
    apply CommGrp.hom_ext
    have h := point_comp_tail_comp_frobeniusTail E p hS r
      (𝟙 (Over.mk (twist E p hS (r + 1)).structureMap))
    rw [Category.id_comp] at h
    simpa only [CommGrp.comp_hom, Grp.comp_hom_hom, CommGrp.natCast_hom_hom_hom] using h
  have hdual := GroupScheme.eq_factorisationDual (tail E p hS r)
    (tail_isogenyOfDegree E p hS r) (frobeniusTail E p hS r) hcomp
  apply GroupScheme.eq_factorisationDual _ (frobeniusTail_isogenyOfDegree E p hS r)
  have heq := GroupScheme.factorisationDual_comp (tail E p hS r) (tail_isogenyOfDegree E p hS r)
  rwa [← hdual] at heq

end

/-- The nonidentity congruence unit with representative 1 + p^(n+1) in the order-p
kernel from level n+2 to level n+1. -/
theorem exists_congruenceUnit_one_add_pow (p n : ℕ) (hp : p.Prime) :
    ∃ u : IgusaOrdinaryCongruence.transitionKernel p n,
      u.val.val.val = 1 + p ^ (n + 1) ∧ u ≠ 1 := by
  let m := p ^ (n + 1)
  have hm : 1 < m := one_lt_pow₀ hp.one_lt (by omega : n + 1 ≠ 0)
  have hdiv : p ∣ m := dvd_pow_self p (by omega : n + 1 ≠ 0)
  have hcop : Nat.Coprime (1 + m) p := by
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hp.not_dvd_one
      ((Nat.dvd_add_iff_left hdiv).mpr h)).symm
  have hlt : 1 + m < p ^ (n + 2) := calc
    _ < m * 2 := by omega
    _ ≤ m * p := Nat.mul_le_mul_left m hp.two_le
    _ = _ := by rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
  let u := ZMod.unitOfCoprime (n := p ^ (n + 2)) (1 + m) (hcop.pow_right _)
  have hu : u ∈ IgusaOrdinaryCongruence.transitionKernel p n := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.cast_natCast
      (pow_dvd_pow p (Nat.le_succ (n + 1))), Nat.cast_add, Nat.cast_one, Units.val_one]
    change (1 : ZMod m) + (m : ZMod m) = 1
    rw [ZMod.natCast_self, add_zero]
  let a : IgusaOrdinaryCongruence.transitionKernel p n := ⟨u, hu⟩
  have ha : a.val.val.val = 1 + m := by
    change (u : ZMod (p ^ (n + 2))).val = _
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]
  refine ⟨a, ha, fun he ↦ ?_⟩
  rw [he] at ha
  change (1 : ZMod (p ^ (n + 2))).val = 1 + m at ha
  rw [ZMod.val_one'' (by omega)] at ha
  omega

noncomputable section

/-- On the upper elliptic scheme, the chosen congruence unit acts by translation by
the Frobenius image of the level-one generator. -/
theorem exists_congruenceUnit_point_pow_eq_mul_frobeniusTail
    {S : Scheme.{u}} (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) {Z : Over S} (n : ℕ)
    (x : Z ⟶ Over.mk (twist E p hS (n + 2)).structureMap) :
    ∃ u : IgusaOrdinaryCongruence.transitionKernel p n, u ≠ 1 ∧
      x ^ u.val.val.val =
        x * ((x ≫ (tail E p hS (n + 1)).hom.hom.hom) ≫
          (frobeniusTail E p hS (n + 1)).hom.hom.hom) := by
  obtain ⟨u, hu, hne⟩ := exists_congruenceUnit_one_add_pow p n Fact.out
  refine ⟨u, hne, ?_⟩
  rw [hu, pow_add, pow_one, point_comp_tail_comp_frobeniusTail]

end

section TransitionPlace

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
  [FiniteDimensional F L] [IsGalois F L]

/-- At a totally ramified place of a transition with the expected Galois group, the
wild congruence element gives a specific nonidentity inertia automorphism. -/
theorem exists_transitionInertiaRepresentative (P : Place k L) {p n : ℕ} [Fact p.Prime]
    (htotal : P.IsTotallyRamified F)
    (ρ : IgusaOrdinaryCongruence.transitionKernel p n ≃* (L ≃ₐ[F] L)) :
    Module.finrank F L = p ∧
      ∃ (u : IgusaOrdinaryCongruence.transitionKernel p n)
        (g : P.integers.decompositionSubgroup F),
        u.val.val.val = 1 + p ^ (n + 1) ∧ g ∈ P.integers.inertiaSubgroup F ∧
          (g : L ≃ₐ[F] L) = ρ u ∧ g ≠ 1 := by
  let D := P.integers.decompositionSubgroup F
  let I := P.integers.inertiaSubgroup F
  have hres := P.relativeDegree_eq_one_of_isTotallyRamified k F htotal
  rw [Place.relativeDegree_def] at hres
  let _ : Algebra.IsSeparable (P.restrict k F).ResidueField P.ResidueField :=
    ⟨fun x ↦ by
      obtain ⟨y, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hres).surjective x
      exact isSeparable_algebraMap y⟩
  have hcard : Nat.card (L ≃ₐ[F] L) = Module.finrank F L := IsGalois.card_aut_eq_finrank F L
  have hI : Nat.card I = Nat.card (L ≃ₐ[F] L) := by
    rw [P.card_inertiaSubgroup F, hcard]
    exact htotal
  have hID : Nat.card I ≤ Nat.card D := Nat.card_le_card_of_injective _ I.subtype_injective
  have hDG : Nat.card D ≤ Nat.card (L ≃ₐ[F] L) :=
    Nat.card_le_card_of_injective _ D.subtype_injective
  have hD : D = ⊤ := Subgroup.eq_top_of_card_eq D (by omega)
  have hfull : I = ⊤ := Subgroup.eq_top_of_card_eq I (show Nat.card I = Nat.card D by omega)
  have hdegree : Module.finrank F L = p := by
    rw [← hcard, ← Nat.card_congr ρ.toEquiv, IgusaOrdinaryCongruence.card_transitionKernel]
  obtain ⟨u, hu, hne⟩ := exists_congruenceUnit_one_add_pow p n Fact.out
  let g : D := ⟨ρ u, hD ▸ Subgroup.mem_top _⟩
  have hg : g ∈ I := hfull ▸ Subgroup.mem_top _
  refine ⟨hdegree, u, g, hu, hg, rfl, fun h ↦ hne (ρ.injective ?_)⟩
  rw [map_one, ← show (g : L ≃ₐ[F] L) = ρ u from rfl, h]
  rfl

end TransitionPlace

end IgusaFormalDisplacement
