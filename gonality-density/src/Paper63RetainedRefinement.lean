import Paper63RetainedRefinementKernel
import Theorem13bRational

/-! The coarse modular open is unchanged by refinement of its fine presentation. -/

open AlgebraicGeometry CategoryTheory TauCeti
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal
open IgusaAuxiliaryModuli IgusaAuxiliaryCommon Theorem13
open scoped MatrixGroups

namespace Paper63RetainedRefinement

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {K : Type} [Field K] {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (hN : (N : K) ≠ 0) (hM : (M : K) ≠ 0)
    (h3N : 3 ≤ N) (h3M : 3 ≤ M) (G : Subgroup (GL (Fin 2) (ZMod N)))

local notation "H" => G.comap (reduceGL hNM)
local notation "qM" => coarseProjection hM h3M H
local notation "qN" => coarseProjection hN h3N G
local notation "forget" => forgetLevel hNM hN hM h3N h3M
local notation "Yₘ" => coarseOpen hM h3M H
local notation "Yₙ" => coarseOpen hN h3N G

local instance : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
local instance : Finite Hᵐᵒᵖ := Finite.of_equiv H MulOpposite.opEquiv

private theorem coarse_invariant (g : Hᵐᵒᵖ) :
    (fullAction hM h3M H g).asIso.hom ≫ forget ≫ qN = forget ≫ qN := by
  let a : G := ⟨reduceGL hNM g.unop.val, g.unop.property⟩
  change (schemeIso hM h3M g.unop.val).hom ≫ forget ≫ qN = _
  rw [forgetLevel_equivariant_assoc]
  exact congrArg (forget ≫ ·) (changeMark_projection hN h3N G a)

/-- The comparison of coarse opens is induced by forgetting part of the full level. -/
def coarseRefinement : Yₘ ⟶ Yₙ :=
  InvariantQuotient.desc (fullAction hM h3M H) (forget ≫ qN)
    (coarse_invariant hNM hN hM h3N h3M G)

@[reassoc]
theorem coarseRefinement_projection :
    qM ≫ coarseRefinement hNM hN hM h3N h3M G = forget ≫ qN :=
  InvariantQuotient.projection_desc InvariantQuotient.hasInvariantAffineCover_of_isAffine _ _

private theorem exists_inverse_on_fine :
    ∃ b : fullLevelScheme K N ⟶ Yₘ, forget ≫ b = qM := by
  refine (exists_forgetLevel_desc hNM hN hM h3N h3M qM ?_).exists
  intro g
  let a : H := ⟨g.val, by
    change reduceGL hNM g.val ∈ G
    rw [MonoidHom.mem_ker.mp g.property]
    exact G.one_mem⟩
  exact changeMark_projection hM h3M H a

private theorem exists_inverse_on_coarse :
    ∃ b : Yₙ ⟶ Yₘ, qN ≫ b = (exists_inverse_on_fine hNM hN hM h3N h3M G).choose := by
  let c := (exists_inverse_on_fine hNM hN hM h3N h3M G).choose
  have hc : forget ≫ c = qM := (exists_inverse_on_fine hNM hN hM h3N h3M G).choose_spec
  have : Surjective forget := forgetLevel_surjective hNM hN hM h3N h3M
  have : Etale forget := (finiteEtale_forgetLevel hNM hN hM h3N h3M).2
  have : Epi forget := Flat.epi_of_flat_of_surjective _
  refine (InvariantQuotient.existsUnique_projection_comp_eq
    (σ := fullAction hN h3N G) InvariantQuotient.hasInvariantAffineCover_of_isAffine c ?_).exists
  intro g
  obtain ⟨m, hm⟩ := reduceGL_surjective hNM g.unop.val
  let a : H := ⟨m, by change reduceGL hNM m ∈ G; exact hm.symm ▸ g.unop.property⟩
  apply (cancel_epi forget).mp
  change forget ≫ (schemeIso hN h3N g.unop.val).hom ≫ c = forget ≫ c
  rw [← hm, ← forgetLevel_equivariant_assoc, hc, changeMark_projection hM h3M H a]

/-- Pulling a subgroup back by reduction gives the same coarse modular open. -/
def coarseRefinementIso : Yₘ ≅ Yₙ where
  hom := coarseRefinement hNM hN hM h3N h3M G
  inv := (exists_inverse_on_coarse hNM hN hM h3N h3M G).choose
  hom_inv_id := by
    apply InvariantQuotient.hom_ext (σ := fullAction hM h3M H)
      InvariantQuotient.hasInvariantAffineCover_of_isAffine
    rw [coarseRefinement_projection_assoc,
      (exists_inverse_on_coarse hNM hN hM h3N h3M G).choose_spec,
      (exists_inverse_on_fine hNM hN hM h3N h3M G).choose_spec, Category.comp_id]
  inv_hom_id := by
    apply InvariantQuotient.hom_ext (σ := fullAction hN h3N G)
      InvariantQuotient.hasInvariantAffineCover_of_isAffine
    have : Surjective forget := forgetLevel_surjective hNM hN hM h3N h3M
    have : Etale forget := (finiteEtale_forgetLevel hNM hN hM h3N h3M).2
    have : Epi forget := Flat.epi_of_flat_of_surjective _
    apply (cancel_epi forget).mp
    let b := (exists_inverse_on_coarse hNM hN hM h3N h3M G).choose
    let c := (exists_inverse_on_fine hNM hN hM h3N h3M G).choose
    let r := coarseRefinement hNM hN hM h3N h3M G
    have hb : qN ≫ b = c := (exists_inverse_on_coarse hNM hN hM h3N h3M G).choose_spec
    have hc : forget ≫ c = qM := (exists_inverse_on_fine hNM hN hM h3N h3M G).choose_spec
    change forget ≫ qN ≫ b ≫ r = forget ≫ qN ≫ 𝟙 _
    calc
      forget ≫ qN ≫ b ≫ r = (forget ≫ c) ≫ r := by
        rw [← Category.assoc qN b r, hb, Category.assoc]
      _ = qM ≫ r := by rw [hc]
      _ = forget ≫ qN := coarseRefinement_projection hNM hN hM h3N h3M G
      _ = forget ≫ qN ≫ 𝟙 _ := by rw [Category.comp_id]

@[reassoc]
theorem coarseRefinementIso_over :
    (coarseRefinementIso hNM hN hM h3N h3M G).hom ≫ coarseStructure hN h3N G =
      coarseStructure hM h3M H := by
  apply InvariantQuotient.hom_ext (σ := fullAction hM h3M H)
    InvariantQuotient.hasInvariantAffineCover_of_isAffine
  change qM ≫ coarseRefinement hNM hN hM h3N h3M G ≫ coarseStructure hN h3N G =
    qM ≫ coarseStructure hM h3M H
  rw [coarseRefinement_projection_assoc, coarseProjection_structure, coarseProjection_structure,
    ← universalFamily_structureMap, ← universalFamily_structureMap]
  exact (forgetFamily hNM hN hM h3N h3M).base_structureMap

/-- Scalar diamonds agree under the isomorphism by reduction of the scalar. -/
@[reassoc]
theorem coarseRefinementIso_diamond (u : (ZMod M)ˣ) :
    (coarseDiamond hM h3M H u).hom ≫ (coarseRefinementIso hNM hN hM h3N h3M G).hom =
      (coarseRefinementIso hNM hN hM h3N h3M G).hom ≫
        (coarseDiamond hN h3N G (ZMod.unitsMap hNM u)).hom := by
  apply InvariantQuotient.hom_ext (σ := fullAction hM h3M H)
    InvariantQuotient.hasInvariantAffineCover_of_isAffine
  change qM ≫ scalarMap hM h3M H u ≫ coarseRefinement hNM hN hM h3N h3M G =
    qM ≫ coarseRefinement hNM hN hM h3N h3M G ≫ scalarMap hN h3N G (ZMod.unitsMap hNM u)
  rw [coarseProjection_scalarMap_assoc, coarseRefinement_projection,
    forgetLevel_equivariant_assoc, coarseRefinement_projection_assoc, coarseProjection_scalarMap,
    reduceGL, Matrix.GeneralLinearGroup.map_scalar]
  rfl


private theorem natCast_rat_ne (n : ℕ) [NeZero n] : (n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne n)

private abbrev fineLevel {n : ℕ} (h : 4 ≤ n) : 3 ≤ n := (by decide : 3 ≤ 4).trans h

/-- The arithmetic coarse open over `ℚ` is canonically independent of passing to
a finer presentation by taking the preimage of the given subgroup. -/
def rationalCoarseRefinementIso
    (h4N : 4 ≤ N) (h4M : 4 ≤ M) :
    rationalCoarseOpen M (G.comap (reduceGL hNM)) h4M ≅ rationalCoarseOpen N G h4N :=
  coarseRefinementIso hNM (natCast_rat_ne N) (natCast_rat_ne M) (fineLevel h4N) (fineLevel h4M) G

@[reassoc]
theorem rationalCoarseRefinementIso_over (h4N : 4 ≤ N) (h4M : 4 ≤ M) :
    (rationalCoarseRefinementIso hNM G h4N h4M).hom ≫ rationalCoarseStructure N G h4N =
      rationalCoarseStructure M (G.comap (reduceGL hNM)) h4M :=
  coarseRefinementIso_over hNM (natCast_rat_ne N) (natCast_rat_ne M) (fineLevel h4N) (fineLevel h4M) G

/-- The rational coarse diamond induced by a scalar change of basis at the fine level. -/
abbrev rationalCoarseScalarDiamond {M : ℕ} [NeZero M]
    (G : Subgroup (GL (Fin 2) (ZMod M))) (h4M : 4 ≤ M) (u : (ZMod M)ˣ) :
    rationalCoarseOpen M G h4M ≅ rationalCoarseOpen M G h4M :=
  coarseDiamond (natCast_rat_ne M) (fineLevel h4M) G u

@[reassoc]
theorem rationalCoarseScalarDiamond_over {M : ℕ} [NeZero M]
    (G : Subgroup (GL (Fin 2) (ZMod M))) (h4M : 4 ≤ M) (u : (ZMod M)ˣ) :
    (rationalCoarseScalarDiamond G h4M u).hom ≫ rationalCoarseStructure M G h4M =
      rationalCoarseStructure M G h4M := by
  let hM := natCast_rat_ne M
  let h3M := fineLevel h4M
  let a := Matrix.GeneralLinearGroup.scalar (Fin 2) u
  apply InvariantQuotient.hom_ext (σ := fullAction hM h3M G)
    InvariantQuotient.hasInvariantAffineCover_of_isAffine
  change coarseProjection hM h3M G ≫ scalarMap hM h3M G u ≫ coarseStructure hM h3M G =
    coarseProjection hM h3M G ≫ coarseStructure hM h3M G
  simpa only [coarseProjection_scalarMap_assoc, coarseProjection_structure] using
    schemeIso_over hM h3M a

@[reassoc]
theorem rationalCoarseRefinementIso_diamond (h4N : 4 ≤ N) (h4M : 4 ≤ M)
    (u : (ZMod M)ˣ) :
    (rationalCoarseScalarDiamond H h4M u).hom ≫ (rationalCoarseRefinementIso hNM G h4N h4M).hom =
      (rationalCoarseRefinementIso hNM G h4N h4M).hom ≫
        (rationalCoarseScalarDiamond G h4N (ZMod.unitsMap hNM u)).hom :=
  coarseRefinementIso_diamond hNM (natCast_rat_ne N) (natCast_rat_ne M)
    (fineLevel h4N) (fineLevel h4M) G u

omit [NeZero N] in
/-- In a fine presentation of a retained-level subgroup, the coarse diamond depends
only on the retained scalar. -/
theorem rationalCoarseScalarDiamond_eq_of_unitsMap_eq (h4M : 4 ≤ M) (u v : (ZMod M)ˣ)
    (huv : ZMod.unitsMap hNM u = ZMod.unitsMap hNM v) :
    rationalCoarseScalarDiamond H h4M u = rationalCoarseScalarDiamond H h4M v := by
  let hM := natCast_rat_ne M
  let h3M := fineLevel h4M
  let scalar := Matrix.GeneralLinearGroup.scalar (Fin 2) (R := ZMod M)
  let a : H := ⟨scalar (v⁻¹ * u), by
    change reduceGL hNM (scalar (v⁻¹ * u)) ∈ G
    have hu : ZMod.unitsMap hNM (v⁻¹ * u) = 1 := by
      rw [map_mul, map_inv, huv, inv_mul_cancel]
    change Matrix.GeneralLinearGroup.map (ZMod.castHom hNM (ZMod N)) (scalar (v⁻¹ * u)) ∈ G
    rw [Matrix.GeneralLinearGroup.map_scalar]
    change Matrix.GeneralLinearGroup.scalar (Fin 2) (ZMod.unitsMap hNM (v⁻¹ * u)) ∈ G
    rw [hu, map_one]
    exact G.one_mem⟩
  have ha : scalar u = scalar v * a.val := by
    change scalar u = scalar v * scalar (v⁻¹ * u)
    rw [← map_mul, mul_inv_cancel_left]
  apply Iso.ext
  apply InvariantQuotient.hom_ext (σ := fullAction hM h3M H)
    InvariantQuotient.hasInvariantAffineCover_of_isAffine
  change coarseProjection hM h3M H ≫ scalarMap hM h3M H u =
    coarseProjection hM h3M H ≫ scalarMap hM h3M H v
  rw [coarseProjection_scalarMap, coarseProjection_scalarMap]
  change (schemeIso hM h3M (scalar u)).hom ≫ coarseProjection hM h3M H =
    (schemeIso hM h3M (scalar v)).hom ≫ coarseProjection hM h3M H
  rw [ha, schemeIso_mul, Category.assoc, changeMark_projection hM h3M H a]

/-- A scalar at the retained level acts on any fine presentation of the coarse open. -/
def rationalCoarseRetainedDiamond {N M : ℕ} [NeZero M] (hNM : N ∣ M)
    (G : Subgroup (GL (Fin 2) (ZMod N))) (h4M : 4 ≤ M) (u : (ZMod N)ˣ) :
    rationalCoarseOpen M (G.comap (reduceGL hNM)) h4M ≅
      rationalCoarseOpen M (G.comap (reduceGL hNM)) h4M :=
  rationalCoarseScalarDiamond (G.comap (reduceGL hNM)) h4M
    (ZMod.unitsMap_surjective hNM u).choose

@[reassoc]
theorem rationalCoarseRetainedDiamond_over {N M : ℕ} [NeZero M] (hNM : N ∣ M)
    (G : Subgroup (GL (Fin 2) (ZMod N))) (h4M : 4 ≤ M) (u : (ZMod N)ˣ) :
    (rationalCoarseRetainedDiamond hNM G h4M u).hom ≫
      rationalCoarseStructure M (G.comap (reduceGL hNM)) h4M =
      rationalCoarseStructure M (G.comap (reduceGL hNM)) h4M :=
  rationalCoarseScalarDiamond_over _ _ _

/-- Any lift of the retained scalar induces the retained diamond. -/
theorem rationalCoarseRetainedDiamond_eq_of_unitsMap_eq {N M : ℕ} [NeZero M] (hNM : N ∣ M)
    (G : Subgroup (GL (Fin 2) (ZMod N))) (h4M : 4 ≤ M)
    (u : (ZMod N)ˣ) (a : (ZMod M)ˣ) (ha : ZMod.unitsMap hNM a = u) :
    rationalCoarseRetainedDiamond hNM G h4M u =
      rationalCoarseScalarDiamond (G.comap (reduceGL hNM)) h4M a :=
  rationalCoarseScalarDiamond_eq_of_unitsMap_eq hNM G h4M _ _
    ((ZMod.unitsMap_surjective hNM u).choose_spec.trans ha.symm)

#print axioms coarseRefinementIso
#print axioms coarseRefinementIso_diamond
#print axioms rationalCoarseRefinementIso_over
#print axioms rationalCoarseScalarDiamond_over
#print axioms rationalCoarseRefinementIso_diamond
#print axioms rationalCoarseScalarDiamond_eq_of_unitsMap_eq
#print axioms rationalCoarseRetainedDiamond_over
#print axioms rationalCoarseRetainedDiamond_eq_of_unitsMap_eq

end
end Paper63RetainedRefinement
