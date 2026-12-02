import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-! The effective degree for the quotient of a principal modular curve in Theorem 1.2. -/

namespace Theorem12

open scoped MatrixGroups
open Matrix

/-- Entrywise reduction of integral matrices of determinant one. -/
abbrev reduction (M : ℕ) : SL(2, ℤ) →* SL(2, ZMod M) :=
  SpecialLinearGroup.map (Int.castRingHom (ZMod M))

private theorem lift_coprime_pair (M : ℕ) [NeZero M] (a c : ZMod M)
    (h : IsCoprime a c) :
    ∃ A C : ℕ, (A : ZMod M) = a ∧ (C : ZMod M) = c ∧ A.Coprime C := by
  let C := c.val + M
  have hC : (C : ZMod M) = c := by simp [C]
  have hC0 : C ≠ 0 := by
    have := NeZero.pos M
    dsimp [C]
    omega
  let ps := C.primeFactors.filter fun p ↦ ¬ p ∣ a.val
  let t := ps.prod id
  refine ⟨a.val + t * M, C, by simp, hC, Nat.coprime_of_dvd ?_⟩
  intro p hp hA hCp
  by_cases ha : p ∣ a.val
  · have htM : p ∣ t * M := by
      simpa [add_comm a.val, Nat.add_sub_cancel] using Nat.dvd_sub hA ha
    rcases hp.dvd_mul.mp htM with ht | hM
    · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp ht
      obtain ⟨hq, hqa⟩ := Finset.mem_filter.mp hq
      have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
      exact hqa (he ▸ ha)
    · let f := ZMod.castHom hM (ZMod p)
      have ha' : f a = 0 := by
        rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
        exact ha
      have hc' : f c = 0 := by
        rw [← hC, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hCp
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨u, v, huv⟩ := h.map f
      simp [ha', hc'] at huv
  · have hpMem : p ∈ ps := Finset.mem_filter.mpr ⟨hp.mem_primeFactors hCp hC0, ha⟩
    have ht : p ∣ t * M := (Finset.dvd_prod_of_mem id hpMem).mul_right M
    exact ha (by simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hA ht)

/-- Every determinant-one matrix modulo a positive integer lifts to an integral
determinant-one matrix. First lift its primitive first column and then correct
the determinant of an arbitrary lift of the second column. -/
theorem reduction_surjective (M : ℕ) [NeZero M] : Function.Surjective (reduction M) := by
  intro g
  obtain ⟨A, C, hA, hC, hcoprime⟩ := lift_coprime_pair M (g 0 0) (g 1 0)
    (SpecialLinearGroup.isCoprime_col g 0)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcoprime
  obtain ⟨B, hB⟩ := ZMod.intCast_surjective (g 0 1)
  obtain ⟨D, hD⟩ := ZMod.intCast_surjective (g 1 1)
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 :=
    (Matrix.det_fin_two g.val).symm.trans g.property
  have hdet : ((M : ℤ) ∣ (A : ℤ) * D - B * C - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hA, hB, hC, hD, hg]
  obtain ⟨e, he⟩ := hdet
  have he' : (A : ℤ) * D - B * C = 1 + M * e := by linarith
  have hnewdet : (A : ℤ) * (D - M * e * u) - (B + M * e * v) * C = 1 := by
    linear_combination he' - (M : ℤ) * e * huv
  refine ⟨⟨!![(A : ℤ), B + M * e * v; (C : ℤ), D - M * e * u],
    by simpa [Matrix.det_fin_two_of] using hnewdet⟩, ?_⟩
  apply Subtype.ext
  ext i j
  change (↑(!![(A : ℤ), B + M * e * v; (C : ℤ), D - M * e * u] i j) : ZMod M) = g i j
  fin_cases i <;> fin_cases j <;> simp [hA, hB, hC, hD]

variable {R : Type*} [CommRing R]

/-- Over a residue ring the scalar subgroup for full-level moduli is the specific
subgroup `{I, -I}`. -/
def signs (R : Type*) [CommRing R] : Subgroup SL(2, R) where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (inv_one)
    · right
      apply inv_eq_of_mul_eq_one_left
      simp

@[simp] theorem mem_signs {g : SL(2, R)} : g ∈ signs R ↔ g = 1 ∨ g = -1 := Iff.rfl

instance signsNormal : (signs R).Normal where
  conj_mem g hg h := by
    rcases mem_signs.mp hg with rfl | rfl <;> simp

/-- The projective index used for the degree to the (j)-line. -/
noncomputable def modularIndex (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  (Γ ⊔ signs ℤ).index

theorem center_int_eq_signs : Subgroup.center SL(2, ℤ) = signs ℤ := by
  ext g
  rw [SpecialLinearGroup.mem_center_iff, mem_signs]
  constructor
  · rintro ⟨r, hr, hscalar⟩
    have hr' : r ^ 2 = 1 := by simpa using hr
    rcases sq_eq_one_iff.mp hr' with rfl | rfl
    · left
      apply Subtype.ext
      simpa using hscalar.symm
    · right
      apply Subtype.ext
      simpa using hscalar.symm
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by norm_num, by simp⟩

/-- The projective index agrees with the index of the actual image in
`PSL₂(ℤ)` as defined in mathlib. -/
theorem modularIndex_eq_psl_index (Γ : Subgroup SL(2, ℤ)) :
    modularIndex Γ =
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)) :
        SL(2, ℤ) →* PSL(2, ℤ))).index := by
  rw [Subgroup.index_map, MonoidHom.range_eq_top_of_surjective _
    (QuotientGroup.mk'_surjective _), Subgroup.index_top, mul_one, QuotientGroup.ker_mk',
    center_int_eq_signs]
  rfl

/-- Reduction modulo level followed by passage to the effective sign quotient. -/
def projectiveReduction (M : ℕ) :
    SL(2, ℤ) →* (SL(2, ZMod M) ⧸ signs (ZMod M)) :=
  (QuotientGroup.mk' _).comp (reduction M)

theorem projectiveReduction_ker (M : ℕ) :
    (projectiveReduction M).ker = CongruenceSubgroup.Gamma M ⊔ signs ℤ := by
  apply le_antisymm
  · intro g hg
    change QuotientGroup.mk' (signs (ZMod M)) (reduction M g) = 1 at hg
    have hr : reduction M g ∈ signs (ZMod M) := (QuotientGroup.eq_one_iff _).mp hg
    rcases mem_signs.mp hr with hr | hr
    · exact (le_sup_left : CongruenceSubgroup.Gamma M ≤ _) (show g ∈ CongruenceSubgroup.Gamma M from hr)
    · have hng : -g ∈ CongruenceSubgroup.Gamma M := by
        change reduction M (-g) = 1
        simp only [SpecialLinearGroup.coe_int_neg, hr, neg_neg]
      have hs : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma M ⊔ signs ℤ :=
        (le_sup_right : signs ℤ ≤ _) (mem_signs.mpr (Or.inr rfl))
      have hg' : -g ∈ CongruenceSubgroup.Gamma M ⊔ signs ℤ :=
        (le_sup_left : CongruenceSubgroup.Gamma M ≤ _) hng
      simpa using (CongruenceSubgroup.Gamma M ⊔ signs ℤ).mul_mem hs hg'
  · apply sup_le
    · intro g hg
      change reduction M g = 1 at hg
      change QuotientGroup.mk' (signs (ZMod M)) (reduction M g) = 1
      rw [hg, map_one]
    · intro g hg
      change QuotientGroup.mk' (signs (ZMod M)) (reduction M g) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      rcases mem_signs.mp hg with rfl | rfl
      · simp
      · exact mem_signs.mpr (Or.inr (by simp))

theorem projectiveReduction_surjective (M : ℕ) [NeZero M] :
    Function.Surjective (projectiveReduction M) :=
  (QuotientGroup.mk'_surjective _).comp (reduction_surjective M)

/-- The projective index may equally be calculated inside the finite residue
group using the effective image of the congruence subgroup. -/
theorem projectiveImage_index {M : ℕ} [NeZero M] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    (Γ.map (projectiveReduction M)).index = modularIndex Γ := by
  rw [Subgroup.index_map, MonoidHom.range_eq_top_of_surjective _
    (projectiveReduction_surjective M), Subgroup.index_top, mul_one, projectiveReduction_ker]
  unfold modularIndex
  rw [← sup_assoc, sup_eq_left.mpr hΓ]

theorem card_residueSigns {M : ℕ} (hM : 3 ≤ M) :
    Nat.card (signs (ZMod M)) = 2 := by
  let a : signs (ZMod M) := 1
  let b : signs (ZMod M) := ⟨-1, Or.inr rfl⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a, b, ?_, ?_⟩
  · intro hab
    have h01 : (1 : ZMod M) = -1 := by
      simpa [a, b] using congrArg (fun x : signs (ZMod M) ↦ x.val 0 0) hab
    have h2 : (2 : ZMod M) = 0 := by
      rw [← one_add_one_eq_two]
      nth_rw 1 [h01]
      exact neg_add_cancel _
    have hd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by exact_mod_cast h2)
    exact (by omega : ¬ M ≤ 2) (Nat.le_of_dvd (by decide) hd)
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases mem_signs.mp x.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

/-- The principal index at level at least three has the usual factor (1/2). -/
theorem principal_modularIndex_eq_card_div_two {M : ℕ} (hM : 3 ≤ M) :
    modularIndex (CongruenceSubgroup.Gamma M) = Nat.card SL(2, ZMod M) / 2 := by
  let : NeZero M := ⟨by omega⟩
  unfold modularIndex
  rw [← projectiveReduction_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ (projectiveReduction_surjective M)]
  rw [Subgroup.card_top, ← Subgroup.index_eq_card, Subgroup.index_eq_card_div,
    card_residueSigns hM]

theorem gamma_le_of_dvd {N M : ℕ} (h : N ∣ M) :
    CongruenceSubgroup.Gamma M ≤ CongruenceSubgroup.Gamma N := by
  intro g hg
  rw [CongruenceSubgroup.Gamma_mem] at hg ⊢
  obtain ⟨ha, hb, hc, hd⟩ := hg
  let f := ZMod.castHom h (ZMod N)
  exact ⟨by simpa [f, ZMod.cast_one h] using congrArg f ha, by simpa [f, ZMod.cast_one h] using congrArg f hb,
    by simpa [f, ZMod.cast_one h] using congrArg f hc, by simpa [f, ZMod.cast_one h] using congrArg f hd⟩

/-- There is a multiple of the level, at least three, still prime to the
auxiliary prime. -/
theorem exists_primeTo_multiple {N l : ℕ} (hN : 0 < N) (hl : l.Prime) (h : ¬ l ∣ N) :
    ∃ M, 3 ≤ M ∧ N ∣ M ∧ ¬ l ∣ M := by
  by_cases h3 : l = 3
  · subst l
    exact ⟨N * 4, by omega, dvd_mul_right _ _,
      fun hm ↦ (hl.dvd_mul.mp hm).elim h (by decide)⟩
  · refine ⟨N * 3, by omega, dvd_mul_right _ _, fun hm ↦ (hl.dvd_mul.mp hm).elim h ?_⟩
    exact fun hd ↦ h3 ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp hd)

theorem modularIndex_pos {M : ℕ} [NeZero M] {Γ : Subgroup SL(2, ℤ)}
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) : 0 < modularIndex Γ := by
  let : (Γ ⊔ signs ℤ).FiniteIndex := Subgroup.finiteIndex_of_le (hΓ.trans le_sup_left)
  exact Subgroup.index_pos

theorem card_projectiveImage_mul_modularIndex {M : ℕ} {Γ : Subgroup SL(2, ℤ)}
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    Nat.card (Γ.map (projectiveReduction M)) * modularIndex Γ =
      modularIndex (CongruenceSubgroup.Gamma M) := by
  let f := projectiveReduction M
  have hk : f.ker ≤ Γ ⊔ signs ℤ := by
    rw [projectiveReduction_ker]
    exact sup_le_sup_right hΓ _
  have hi := Subgroup.relIndex_mul_index hk
  rw [Subgroup.relIndex_ker] at hi
  have hmap : (Γ ⊔ signs ℤ).map f = Γ.map f := by
    have hs : (signs ℤ).map f = ⊥ := (Subgroup.map_eq_bot_iff _).mpr (by
      rw [projectiveReduction_ker]
      exact le_sup_right)
    rw [Subgroup.map_sup, hs, sup_bot_eq]
  rw [hmap, projectiveReduction_ker] at hi
  exact hi

section FixedField

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {M : ℕ}

/-- The fixed field of the effective reduction of `Γ` acting on the principal
level field. The geometric comparison identifies this field with the function
field of the quotient curve. -/
noncomputable def congruenceFixedField
    (ρ : (SL(2, ZMod M) ⧸ signs (ZMod M)) →* (L ≃ₐ[k] L))
    (Γ : Subgroup SL(2, ℤ)) : IntermediateField k L :=
  IntermediateField.fixedField ((Γ.map (projectiveReduction M)).map ρ)

/-- Once the projective level action is faithful, Artin's theorem identifies
the field extension degree with the order of the effective subgroup. -/
theorem fixedField_degree_mul_modularIndex [NeZero M]
    (ρ : (SL(2, ZMod M) ⧸ signs (ZMod M)) →* (L ≃ₐ[k] L))
    (hρ : Function.Injective ρ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    Module.finrank (congruenceFixedField ρ Γ) L * modularIndex Γ =
      modularIndex (CongruenceSubgroup.Gamma M) := by
  let H := Γ.map (projectiveReduction M)
  let A := H.map ρ
  let : Finite A := Finite.of_surjective (ρ.subgroupMap H) (ρ.subgroupMap_surjective H)
  let : Fintype A := Fintype.ofFinite A
  have he : Nat.card A = Nat.card H :=
    (Nat.card_congr (H.equivMapOfInjective ρ hρ).toEquiv).symm
  have hd : Module.finrank (congruenceFixedField ρ Γ) L = Nat.card A := by
    rw [Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card A L
  rw [hd, he]
  exact card_projectiveImage_mul_modularIndex hΓ

theorem fixedField_degree_eq_modularIndex_div [NeZero M]
    (ρ : (SL(2, ZMod M) ⧸ signs (ZMod M)) →* (L ≃ₐ[k] L))
    (hρ : Function.Injective ρ) (Γ : Subgroup SL(2, ℤ))
    (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    Module.finrank (congruenceFixedField ρ Γ) L =
      modularIndex (CongruenceSubgroup.Gamma M) / modularIndex Γ := by
  rw [← fixedField_degree_mul_modularIndex ρ hρ Γ hΓ,
    Nat.mul_div_cancel _ (modularIndex_pos hΓ)]

/-- Artin's degree formula stated directly for the action of `SL₂(ℤ/Mℤ)`
on the principal level field. The signs belong to its kernel and therefore
act trivially even when the original congruence subgroup omits `-I`. -/
theorem fixedField_residueAction_degree_mul_modularIndex [NeZero M]
    (ρ : SL(2, ZMod M) →* (L ≃ₐ[k] L)) (hρ : ρ.ker = signs (ZMod M))
    (Γ : Subgroup SL(2, ℤ)) (hΓ : CongruenceSubgroup.Gamma M ≤ Γ) :
    Module.finrank (IntermediateField.fixedField ((Γ.map (reduction M)).map ρ)) L *
        modularIndex Γ = modularIndex (CongruenceSubgroup.Gamma M) := by
  let ρ' := QuotientGroup.lift (signs (ZMod M)) ρ hρ.ge
  have hfaithful : Function.Injective ρ' := (QuotientGroup.injective_lift_iff _ _ _).mpr hρ.symm
  have hmap : (Γ.map (projectiveReduction M)).map ρ' = (Γ.map (reduction M)).map ρ := by
    rw [Subgroup.map_map, Subgroup.map_map]
    unfold projectiveReduction
    rw [← MonoidHom.comp_assoc, QuotientGroup.lift_comp_mk']
  have hd := fixedField_degree_mul_modularIndex ρ' hfaithful Γ hΓ
  unfold congruenceFixedField at hd
  rwa [hmap] at hd


end FixedField

#print axioms reduction_surjective
#print axioms principal_modularIndex_eq_card_div_two
#print axioms projectiveImage_index
#print axioms modularIndex_eq_psl_index
#print axioms gamma_le_of_dvd
#print axioms card_projectiveImage_mul_modularIndex
#print axioms fixedField_degree_eq_modularIndex_div
#print axioms fixedField_residueAction_degree_mul_modularIndex
#print axioms exists_primeTo_multiple

end Theorem12
