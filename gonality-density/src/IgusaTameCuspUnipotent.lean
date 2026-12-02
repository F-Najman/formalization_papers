import IgusaTameCuspFunctionField

/-! # The unipotent stabilizer of the normalized Tate cusp -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry
open IgusaTameCuspInertia IgusaTameAction IgusaMarkedTower IgusaFullLevelUniversal
open IgusaGonality IgusaModularDegree IgusaAuxiliaryCurve
open scoped MatrixGroups IntermediateField LaurentSeries WithZero

namespace IgusaTameCusp

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p] (T : Mark K p N)

private abbrev F := K⸨X⸩
private abbrev L := CuspLevel K N

local instance : Field (L (K := K) (N := N)) :=
  TauCeti.LaurentSeries.Level.instField K ⟨N, NeZero.pos N⟩
local instance : Algebra (F (K := K)) (L (K := K) (N := N)) :=
  TauCeti.LaurentSeries.Level.instAlgebraLaurentSeries K ⟨N, NeZero.pos N⟩
local instance : Algebra K (L (K := K) (N := N)) :=
  TauCeti.LaurentSeries.Level.instAlgebra K ⟨N, NeZero.pos N⟩

/-- The basis-change element whose action on the Tate level is induced by its
standard Kummer generator. -/
def unipotentElement (r : ZMod N) : LevelGroup p 0 N :=
  (1, Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) r)

private abbrev oneUnipotent : LevelGroup p 0 N :=
  unipotentElement (p := p) (1 : ZMod N)

private abbrev ρ (g : LevelGroup p 0 N) :=
  T.tameFieldAction (Theorem12.tameComponent_stable T) g

private abbrev ι := T.base.fromSpecStalk (genericPoint T.base) ≫ T.inclusion

variable (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)

private abbrev kummer :=
  TauCeti.LaurentSeries.Level.kummer K ⟨N, NeZero.pos N⟩ ζ

/-- The generic field embedding of the Tate marking intertwines the basis-change
action with the Kummer automorphism of the punctured level disk. -/
theorem tate_branch_embedding_unipotent
    (φ : T.base.functionField →ₐ[K] (L (K := K) (N := N)))
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ι T = classifying ζ hζ T.tame)
    (x : T.base.functionField) :
    φ (ρ T oneUnipotent x) = kummer ζ (φ x) := by
  let f := (componentIso T.tame T.fine T.point (Theorem12.tameComponent_stable T) (oneUnipotent (p := p) (N := N)).2).hom
  have hf : f ≫ T.inclusion = T.inclusion ≫
      (schemeIso T.tame T.fine (upperUnipotent (1 : ZMod N))).hom :=
    componentMap_over T.tame T.fine T.point (Theorem12.tameComponent_stable T) (oneUnipotent (p := p) (N := N)).2
  let t := T.base.fromSpecStalk (genericPoint T.base)
  let r := CommRingCat.ofHom φ.toRingHom
  let c := CommRingCat.ofHom (kummer ζ).toRingHom
  have H : Spec.map (f.functionFieldMap ≫ r) ≫ ι T = Spec.map (r ≫ c) ≫ ι T := by
    calc
      _ = Spec.map r ≫ t ≫ f ≫ T.inclusion := by
        simp only [Spec.map_comp, ι, t, Category.assoc,
          Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk_assoc]
      _ = (Spec.map r ≫ ι T) ≫ (schemeIso T.tame T.fine (upperUnipotent (1 : ZMod N))).hom := by
        rw [hf]
        simp only [t, ι, Category.assoc]
      _ = Spec.map c ≫ Spec.map r ≫ ι T := by
        change Spec.map r ≫ ι T = classifying ζ hζ T.tame at hφ
        rw [hφ]
        exact cuspMark_classify_comp_upper_one K N ζ hζ T.tame T.fine
      _ = _ := by rw [Spec.map_comp, Category.assoc]
  have Hr := Spec.map_injective ((cancel_mono (ι T)).mp H)
  exact congrArg (fun (u : T.base.functionField ⟶ CommRingCat.of (L (K := K) (N := N))) => u x) Hr

/-- The standard upper unipotent stabilizes the normalized Tate place on the
actual selected modular component. -/
theorem tate_branch_place_unipotent
    (φ : T.base.functionField →ₐ[K] (L (K := K) (N := N)))
    (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ι T = classifying ζ hζ T.tame)
    (P : Place K T.base.functionField) {e : ℕ} (he : 0 < e)
    (hord : ∀ x, (levelValuation K N).ord (φ x) = (e : ℤ) * P.ord x) :
    P.map (ρ T oneUnipotent) = P := by
  have hinv (x : T.base.functionField) : P.ord (ρ T oneUnipotent x) = P.ord x := by
    have H := hord (ρ T oneUnipotent x)
    rw [tate_branch_embedding_unipotent T ζ hζ φ hφ, Valuation.ord_def,
      TauCeti.LaurentSeries.Level.valuation_algEquiv_apply (kummer ζ), ← Valuation.ord_def,
      hord] at H
    exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast he.ne') H.symm
  apply Place.integers_injective
  ext x
  rw [Place.mem_integers_map_iff, Place.mem_integers_iff_ord_nonneg, Place.mem_integers_iff_ord_nonneg]
  have H := hinv ((ρ T oneUnipotent).symm x)
  rw [AlgEquiv.apply_symm_apply] at H
  rw [H]

omit [NeZero N] [Fact p.Prime] in
private theorem oneUnipotent_pow (n : ℕ) :
    (oneUnipotent (p := p) (N := N)) ^ n = unipotentElement (p := p) (n : ZMod N) := by
  induction n with
  | zero =>
    simp [unipotentElement, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply Prod.ext
    · simp [unipotentElement]
    · change Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide)
          (n : ZMod N) *
        Matrix.SpecialLinearGroup.transvection (by decide) (1 : ZMod N) =
        Matrix.SpecialLinearGroup.transvection (by decide) (↑(n + 1) : ZMod N)
      rw [← Matrix.SpecialLinearGroup.transvection_add, Nat.cast_succ]

omit [NeZero N] [Fact p.Prime] in
private theorem unipotentElement_entry (r : ZMod N) :
    ((unipotentElement (p := p) r).2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1 = r := by
  simp [unipotentElement, Matrix.SpecialLinearGroup.transvection, Matrix.transvection,
    show (0 : Fin 2) ≠ 1 by decide]

/-- The order of the field action of the upper transvection is precisely the tame level. -/
theorem tame_unipotent_order :
    orderOf (ρ T oneUnipotent) = N := by
  apply (orderOf_eq_iff (NeZero.pos N)).mpr
  refine ⟨?_, ?_⟩
  · rw [← map_pow, oneUnipotent_pow]
    simp [unipotentElement, Matrix.SpecialLinearGroup.transvection_coeff_zero]
    exact map_one _
  · intro m hm hm₀ H
    rw [← map_pow, oneUnipotent_pow] at H
    have Hk : unipotentElement (p := p) (m : ZMod N) ∈
        (T.tameFieldAction (Theorem12.tameComponent_stable T)).ker := H
    rw [IgusaTameKernel.tame_kernel_all] at Hk
    change unipotentElement (p := p) (m : ZMod N) ∈ Subgroup.zpowers (diagonalSign p 0 N) at Hk
    obtain ⟨z, hz⟩ := Hk
    have hsign : orderOf (diagonalSign p 0 N) = 2 := by
      apply orderOf_eq_prime _ (diagonalSign_ne_one T.fine)
      ext <;> simp [diagonalSign, sq]
    change diagonalSign p 0 N ^ z = unipotentElement (p := p) (m : ZMod N) at hz
    rw [← zpow_mod_orderOf, hsign] at hz
    have hentry : (m : ZMod N) = 0 := by
      have hh := congrArg (fun g : LevelGroup p 0 N =>
        (g.2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1) hz
      change ((diagonalSign p 0 N ^ (z % 2)).2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1 =
        ((unipotentElement (p := p) (m : ZMod N)).2 : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1 at hh
      rw [unipotentElement_entry] at hh
      have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
      rcases hmod with h | h <;> rw [h] at hh
      · simpa [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] using hh.symm
      · simpa [diagonalSign, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] using hh.symm
    exact (not_le_of_gt hm) (Nat.le_of_dvd hm₀ ((ZMod.natCast_eq_zero_iff m N).mp hentry))

/-- The selected component carrying the Tate marking has a normalized j-pole whose
order divides the level and is fixed by an actual unipotent action of order N. -/
theorem exists_tate_branch_inertia
    (hc : cuspMarkPoint K N ζ hζ T.tame ∈ connectedComponent T.point) :
    ∃ (P : Place K T.base.functionField) (g : LevelGroup p 0 N),
      P.ord (tameJ T) < 0 ∧ (-P.ord (tameJ T)).toNat ∣ N ∧
      orderOf (T.tameFieldAction (Theorem12.tameComponent_stable T) g) = N ∧
      P.map (T.tameFieldAction (Theorem12.tameComponent_stable T) g) = P := by
  obtain ⟨φ, P, e, hφ, he, hord, hP, hdiv⟩ := exists_tate_branch_place ζ hζ hc
  exact ⟨P, oneUnipotent, hP, hdiv, tame_unipotent_order T,
    tate_branch_place_unipotent T ζ hζ φ hφ P he hord⟩

#print axioms tate_branch_embedding_unipotent
#print axioms tate_branch_place_unipotent
#print axioms tame_unipotent_order
#print axioms exists_tate_branch_inertia

end

end IgusaTameCusp
