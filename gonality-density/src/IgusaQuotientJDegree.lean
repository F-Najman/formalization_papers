import IgusaTameJRefinement

/-! # The j-function on proper modular quotients and the index of its field -/
open AlgebraicGeometry CategoryTheory TauCeti
open IgusaGonality IgusaMarkedTower IgusaAuxiliaryOrdinary IgusaAuxiliaryCurve
open scoped MatrixGroups IntermediateField
namespace IgusaModularDegree
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N M p : ℕ} [NeZero M]
    [Fact p.Prime] [CharP K p] (T : Mark K p M)
local notation "hs" => Theorem12.tameComponent_stable T

/-- The j-value in the positive primitive field forgets its Igusa generator. -/
def positiveJ (n : ℕ) : (T.positive n).functionField := (T.projection n).functionFieldMap (tameJ T)

theorem positiveJ_fixed (n : ℕ) (g : LevelGroup p (n+1) M) :
    T.jointFieldAction hs n g (positiveJ T n) = positiveJ T n := by
  let a := (T.jointIso hs n g).hom
  let b := (IgusaTameAction.componentIso T.tame T.fine T.point hs g.2).hom
  have H := tameJ_fixed T (1,g.2)
  change b.functionFieldMap (tameJ T) = tameJ T at H
  change a.functionFieldMap ((T.projection n).functionFieldMap (tameJ T)) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp]
  have hw : a ≫ T.projection n = T.projection n ≫ b := projection_jointMap T hs n g
  simp only [hw, Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply, H, positiveJ]

theorem positiveJ_degree (n : ℕ) :
    Module.finrank K⟮positiveJ T n⟯ (T.positive n).functionField =
    Module.finrank K⟮tameJ T⟯ T.base.functionField * (p^(n+1)).totient :=
  (degree_pullback ((T.projection n).functionFieldAlgHom K) (tameJ T)).trans
    (congrArg (_ * ·) (T.baseImage_degree n))

private def fixedJ {L G : Type} [Field L] [Algebra K L] [Group G]
    (ρ : G →* (L ≃ₐ[K] L)) (H : Subgroup G) (x : L) (hx : ∀ g, ρ g x = x) :
    IntermediateField.fixedField (H.map ρ) :=
  ⟨x, (IntermediateField.mem_fixedField_iff _ _).mpr (by rintro _ ⟨g,_,rfl⟩; exact hx g)⟩

/-- The elliptic j-invariant descends to the field of each subgroup quotient. -/
def invariantJ (hNM : N ∣ M) : (e : ℕ) → (H : Subgroup (LevelGroup p e N)) → quotientField T hNM e H
  | 0,H => fixedJ (T.tameFieldAction hs) (H.comap (tameReduction p 0 hNM)) _ (tameJ_fixed T)
  | n+1,H => fixedJ (T.jointFieldAction hs n) (H.comap (tameReduction p (n+1) hNM)) _ (positiveJ_fixed T n)

def quotientJ (hNM : N ∣ M) (e : ℕ) (H : Subgroup (LevelGroup p e N)) :
    (quotientCurve T hNM e H).toScheme.functionField :=
  (quotientCurveFunctionField T hNM e H).symm (invariantJ T hNM e H)

omit [IsAlgClosed K] in
private theorem fixedJ_degree {L G : Type} [Field L] [Algebra K L] [Group G] [Finite G]
    (ρ : G →* (L ≃ₐ[K] L)) (H : Subgroup G) (x : L) (hx : ∀ g, ρ g x = x)
    (hker : ρ.ker ≤ H) (hc : Nat.card ρ.ker = 2)
    {m D : ℕ} (hg : Nat.card G = 2*(m*D)) (hd : Module.finrank K⟮x⟯ L = m*D) :
    Module.finrank K⟮fixedJ ρ H x hx⟯ (IntermediateField.fixedField (H.map ρ)) = H.index := by
  let A := IntermediateField.fixedField (H.map ρ)
  have := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  have hpos : 0 < Module.finrank A L := Module.finrank_pos
  have hf := degree_pullback A.val (fixedJ ρ H x hx)
  rw [IntermediateField.fieldRange_val] at hf
  have he := fixedField_degree_mul_index ρ H hker hc hg
  apply Nat.eq_of_mul_eq_mul_right hpos
  exact hf.symm.trans (hd.trans (he.symm.trans (mul_comm _ _)))

omit [IsAlgClosed K] in
private theorem degree_equiv {L F : Type} [Field L] [Field F] [Algebra K L] [Algebra K F]
    (a : L ≃ₐ[K] F) (z : F) :
    Module.finrank K⟮a.symm z⟯ L = Module.finrank K⟮z⟯ F := by
  have h := degree_pullback a.toAlgHom (a.symm z)
  rw [show a.toAlgHom (a.symm z) = z from a.apply_symm_apply _, AlgHom.fieldRange_eq_top.mpr a.surjective,
    IntermediateField.finrank_top, mul_one] at h
  exact h.symm

/-- The function on the projective quotient has degree [G:H], given the
principal j-degree on its chosen tame component. -/
theorem quotientJ_degree_of_tame (hNM : N ∣ M) (e : ℕ) (H : Subgroup (LevelGroup p e N))
    (hH : diagonalSign p e N ∈ H) (hd : Module.finrank K⟮tameJ T⟯ T.base.functionField = principalIndex M) :
    Module.finrank K⟮quotientJ T hNM e H⟯ (quotientCurve T hNM e H).toScheme.functionField = H.index := by
  rw [quotientJ, degree_equiv]
  rw [← tameReduction_index_comap hNM H]
  have hs' := (diagonalSign_mem_comap_tameReduction hNM H).mpr hH
  cases e with
  | zero =>
    let ρ := T.tameFieldAction hs
    have hc : Nat.card ρ.ker = 2 := by rw [show ρ.ker = _ from IgusaTameKernel.tame_kernel_all T]; exact signs_card T 0
    exact fixedJ_degree ρ _ _ (tameJ_fixed T) ((IgusaTameKernel.tame_kernel_all T) ▸ Subgroup.zpowers_le.mpr hs') hc
      (card_igusa_level_group (p := p) (e := 0) Fact.out T.fine) (by simpa using hd)
  | succ n =>
    let : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let ρ := T.jointFieldAction hs n
    have hc : Nat.card ρ.ker = 2 := by rw [show ρ.ker = _ from T.joint_kernel n]; exact signs_card T (n+1)
    exact fixedJ_degree ρ _ _ (positiveJ_fixed T n) ((T.joint_kernel n) ▸ Subgroup.zpowers_le.mpr hs') hc
      (card_igusa_level_group (p := p) (e := n+1) Fact.out T.fine) (by rw [positiveJ_degree, hd, mul_comm])

#print axioms quotientJ_degree_of_tame
end
end IgusaModularDegree
