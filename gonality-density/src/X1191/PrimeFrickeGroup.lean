import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Comap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-! The Fricke double cover and its cusp action at prime level. -/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti RiemannSurface
open Subgroup.CompactifiedQuotient MulAction
open _root_.UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace X1191.PrimeFrickeGroup
noncomputable section

variable (p : ℕ) [Fact (Nat.Prime p)]

abbrev group := (Gamma0 p).map sl2zToPSL2R

/-- The class of the positive-determinant Fricke matrix in `PSL₂(ℝ)`. -/
def matrix : PSL(2, ℝ) :=
  glPosToPSL2R ⟨frickeGL ℝ p, (Matrix.mem_glpos _).mpr val_det_frickeGL_pos⟩

private theorem matrix_smul (τ : ℍ) : (matrix p) • τ = frickeGL ℝ p • τ :=
  glPosToPSL2R_smul _ _

theorem matrix_square : (matrix p) * (matrix p) = 1 := by
  apply eq_of_smul_eq_smul (α := ℍ)
  intro τ
  rw [mul_smul, (matrix_smul p), (matrix_smul p), ← mul_smul, ← sq, frickeGL_sq, glScalar_smul, one_smul]

private theorem conjugate_matrix (g : Gamma0 p) :
    (matrix p) * sl2zToPSL2R g.val = sl2zToPSL2R (frickeConjSL g) * (matrix p) := by
  apply eq_of_smul_eq_smul (α := ℍ)
  intro τ
  simp only [mul_smul, matrix_smul p, sl2zToPSL2R_smul]
  change frickeGL ℝ p • (mapGL ℝ g.val • τ) = mapGL ℝ (frickeConjSL g) • (frickeGL ℝ p • τ)
  rw [← mul_smul, ← mul_smul, frickeGL_mul_mapGL]

/-- Conjugation by the Fricke matrix preserves the effective Γ₀(p) subgroup. -/
theorem normalizes : ConjAct.toConjAct (matrix p) • (group p) = (group p) := by
  have hinv : (matrix p)⁻¹ = (matrix p) := inv_eq_of_mul_eq_one_right (matrix_square p)
  have hclosed (x : PSL(2, ℝ)) (hx : x ∈ (group p)) : (matrix p) * x * (matrix p) ∈ (group p) := by
    obtain ⟨g, hg, rfl⟩ := hx
    refine ⟨frickeConjSL ⟨g, hg⟩, frickeConjSL_mem_Gamma0 _, ?_⟩
    rw [(conjugate_matrix p) ⟨g, hg⟩, mul_assoc, (matrix_square p), mul_one]
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.toConjAct_smul, hinv, hinv]
  constructor
  · intro h
    have h' := hclosed _ h
    rwa [← mul_assoc (matrix p) ((matrix p) * x) (matrix p), ← mul_assoc (matrix p) (matrix p), (matrix_square p), one_mul, mul_assoc, (matrix_square p), mul_one] at h'
  · exact hclosed _

private abbrev infC := (Gamma0 p).cuspOrbitOfSL2Z 1
private abbrev zeroC := (Gamma0 p).cuspOrbitOfSL2Z ModularGroup.S

private theorem cusps_ne : (infC p) ≠ (zeroC p) := by
  rw [infC, zeroC, ne_eq, cuspOrbitOfSL2Z_Gamma0_eq_iff]
  simp [ModularGroup.coe_S]
  intro h
  exact (Fact.out : Nat.Prime p).ne_one (Nat.dvd_one.mp (by exact_mod_cast h))

private theorem swap_cusps : Subgroup.cuspOrbitConjEquiv (normalizes p) (infC p) = (zeroC p) := by
  have hm : (matrix p) • (OnePoint.infty : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [matrix, glPosToPSL2R_apply, Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff]
    simp [glPosToSL2R_coe_matrix, frickeGL, Matrix.smul_apply, (Fact.out : Nat.Prime p).ne_zero]
  have hs : sl2zToPSL2R ModularGroup.S • (OnePoint.infty : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    exact TauCeti.UpperHalfPlane.pslS_smul_infty
  apply Subtype.ext
  change (Subgroup.cuspOrbitConjEquiv (normalizes p)
    ((group p).cuspOrbitMk _) : (group p).BoundaryOrbit) = _
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk, Subgroup.cuspOrbitMk_val, zeroC, Subgroup.cuspOrbitOfSL2Z_val]
  change Quotient.mk'' ((matrix p) • (sl2zToPSL2R 1 • (OnePoint.infty : OnePoint ℝ))) = _
  rw [map_one, one_smul, hm, hs]

/-- The two cusps of a prime-level modular curve are exchanged by the Fricke involution. -/
theorem cusp_not_fixed (c : (group p).CuspOrbit) : Subgroup.cuspOrbitConjEquiv (normalizes p) c ≠ c := by
  obtain ⟨z,hz,hu⟩ := (Nat.card_eq_two_iff' (infC p)).mp (card_cuspOrbit_Gamma0_of_prime (p := p))
  by_cases h : c = (infC p)
  · simpa only [h,(swap_cusps p)] using (cusps_ne p).symm
  · have hc : c = (zeroC p) := (hu _ h).trans (hu _ (cusps_ne p).symm).symm
    rw [hc]
    intro hfix
    exact (cusps_ne p) ((Subgroup.cuspOrbitConjEquiv (normalizes p)).injective ((swap_cusps p).trans hfix.symm))

private theorem inv_matrix : (matrix p)⁻¹ = (matrix p) := inv_eq_of_mul_eq_one_right (matrix_square p)

private theorem cancel_right (x : PSL(2, ℝ)) : x * (matrix p) * (matrix p) = x := by
  rw [mul_assoc, (matrix_square p), mul_one]

private theorem cancel_left (x : PSL(2, ℝ)) : (matrix p) * ((matrix p) * x) = x := by
  rw [← mul_assoc, (matrix_square p), one_mul]

private theorem conj_mem {x : PSL(2, ℝ)} (hx : x ∈ (group p)) : (matrix p) * x * (matrix p) ∈ (group p) := by
  have h := Subgroup.smul_mem_pointwise_smul x (ConjAct.toConjAct (matrix p)) (group p) hx
  rwa [(normalizes p), ConjAct.toConjAct_smul, (inv_matrix p)] at h

/-- The union of `Γ₀(p)` and its Fricke coset in `PSL₂(ℝ)`. -/
def extended : Subgroup PSL(2, ℝ) where
  carrier := {g | g ∈ (group p) ∨ g * (matrix p) ∈ (group p)}
  one_mem' := .inl (group p).one_mem
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact .inl ((group p).mul_mem ha hb)
    · exact .inr (mul_assoc a b (matrix p) ▸ (group p).mul_mem ha hb)
    · apply Or.inr
      have h := (group p).mul_mem ha ((conj_mem p) hb)
      simpa only [mul_assoc, (cancel_left p)] using h
    · apply Or.inl
      have h := (group p).mul_mem ha ((conj_mem p) hb)
      simpa only [mul_assoc, (cancel_left p), (matrix_square p), mul_one] using h
  inv_mem' {a} ha := by
    rcases ha with ha | ha
    · exact .inl ((group p).inv_mem ha)
    · apply Or.inr
      have h := (conj_mem p) ((group p).inv_mem ha)
      simpa only [_root_.mul_inv_rev, (inv_matrix p), (cancel_left p)] using h

theorem mem_iff (g : PSL(2, ℝ)) : g ∈ (extended p) ↔ g ∈ (group p) ∨ g * (matrix p) ∈ (group p) := Iff.rfl

theorem le_extended : (group p) ≤ (extended p) := fun _ hg ↦ .inl hg

theorem matrix_mem : (matrix p) ∈ (extended p) := .inr ((matrix_square p) ▸ (group p).one_mem)

theorem matrix_notMem : (matrix p) ∉ (group p) :=
  fun h ↦ by
    have he := congrFun (Subgroup.compactifiedQuotientConj_of_mem h (normalizes p))
      (ofCusp (infC p))
    rw [Subgroup.compactifiedQuotientConj_ofCusp, swap_cusps p, id_eq] at he
    exact (cusps_ne p).symm (ofCusp.inj he)

/-- Adjoining the Fricke involution gives exactly this subgroup. -/
theorem generated : (group p) ⊔ Subgroup.zpowers (matrix p) = (extended p) := by
  refine le_antisymm (sup_le (le_extended p) ((Subgroup.zpowers_le).mpr (matrix_mem p))) ?_
  intro g hg
  rcases hg with h | h
  · exact (show (group p) ≤ (group p) ⊔ Subgroup.zpowers (matrix p) from le_sup_left) h
  · have h₁ := (show (group p) ≤ (group p) ⊔ Subgroup.zpowers (matrix p) from le_sup_left) h
    have h₂ := (show Subgroup.zpowers (matrix p) ≤ (group p) ⊔ Subgroup.zpowers (matrix p) from le_sup_right)
      (Subgroup.mem_zpowers (matrix p))
    simpa only [(cancel_right p)] using ((group p) ⊔ Subgroup.zpowers (matrix p)).mul_mem h₁ h₂

theorem relative_index : (group p).relIndex (extended p) = 2 :=
  Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨(matrix p), (matrix_mem p), (matrix_notMem p), fun g hg ↦ (((mem_iff p) g).mp hg).symm⟩

instance : (group p).IsFiniteRelIndex (extended p) := ⟨by rw [(relative_index p)]; decide⟩

instance : DiscreteTopology (extended p) :=
  (Subgroup.discreteTopology_iff_of_isFiniteRelIndex (le_extended p)).mp inferInstance

theorem cofinite : (extended p).IsCofinite :=
  ((Subgroup.isCofinite_iff_isCofinite_and_finiteIndex (le_extended p)).mp
    (Gamma0 p).isCofinite_map_sl2zToPSL2R).1

instance : CompactSpace (extended p).CompactifiedQuotient := (cofinite p).compactSpace_compactifiedQuotient

abbrev projection := Fuchsian.compactifiedQuotientFiniteHolomorphicMap (le_extended p)

theorem projection_degree : degree (projection p) = 2 :=
  (Subgroup.degree_compactifiedQuotientMap (le_extended p)).trans (relative_index p)

private theorem orbit_iff {X : Type*} [MulAction PSL(2, ℝ) X] (x y : X) :
    Quotient.mk (MulAction.orbitRel (extended p) X) x = Quotient.mk _ y ↔
      Quotient.mk (MulAction.orbitRel (group p) X) y = Quotient.mk _ x ∨
      Quotient.mk (MulAction.orbitRel (group p) X) y = Quotient.mk _ ((matrix p) • x) := by
  constructor
  · intro h
    obtain ⟨⟨g,hg⟩, hy⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h.symm)
    change g • x = y at hy
    rcases ((mem_iff p) _).mp hg with hh | hh
    · exact Or.inl (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨⟨g,hh⟩,hy⟩))
    · apply Or.inr <| Quotient.sound <| MulAction.orbitRel_apply.mpr ?_
      refine ⟨⟨g * (matrix p),hh⟩, ?_⟩
      change (g * (matrix p)) • ((matrix p) • x) = y
      rwa [← mul_smul, (cancel_right p)]
  · intro h
    symm
    apply Quotient.sound <| MulAction.orbitRel_apply.mpr ?_
    rcases h with h | h
    · obtain ⟨⟨g,hg⟩, hy⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
      exact ⟨⟨g,(le_extended p) hg⟩,hy⟩
    · obtain ⟨⟨g,hg⟩, hy⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
      refine ⟨⟨g * (matrix p), (extended p).mul_mem ((le_extended p) hg) (matrix_mem p)⟩, ?_⟩
      change (g * (matrix p)) • x = y
      rw [mul_smul]
      exact hy

/-- On interior points and cusps alike the fibers consist precisely of Fricke orbits. -/
theorem projection_eq_iff (x y : (group p).CompactifiedQuotient) : (projection p) x = (projection p) y ↔
    y = x ∨ y = Subgroup.compactifiedQuotientConj (normalizes p) x := by
  change Subgroup.compactifiedQuotientMap (le_extended p) x = Subgroup.compactifiedQuotientMap (le_extended p) y ↔ _
  cases x with
  | ofQuotient x =>
    cases y with
    | ofCusp y => simp
    | ofQuotient y =>
      obtain ⟨x,rfl⟩ := Quotient.exists_rep x
      obtain ⟨y,rfl⟩ := Quotient.exists_rep y
      simpa only [Subgroup.compactifiedQuotientMap_ofQuotient, TauCeti.Setoid.map_of_le_mk,
        Subgroup.compactifiedQuotientConj_ofQuotient, Subgroup.quotientConjHomeomorph_mk,
        Subgroup.CompactifiedQuotient.ofQuotient.injEq] using (orbit_iff p) x y
  | ofCusp x =>
    cases y with
    | ofQuotient y => simp
    | ofCusp y =>
      obtain ⟨x,rfl⟩ := Subgroup.cuspOrbitMk_surjective x
      obtain ⟨y,rfl⟩ := Subgroup.cuspOrbitMk_surjective y
      simpa only [Subgroup.compactifiedQuotientMap_ofCusp, Subgroup.cuspOrbitMap_cuspOrbitMk,
        Subgroup.compactifiedQuotientConj_ofCusp, Subgroup.cuspOrbitConjEquiv_cuspOrbitMk,
        Subgroup.CompactifiedQuotient.ofCusp.injEq, Subtype.ext_iff, Subgroup.cuspOrbitMk_val] using
        (orbit_iff p) (x : OnePoint ℝ) (y : OnePoint ℝ)


end
end X1191.PrimeFrickeGroup
