import IgusaCoincidenceDegree

/-! # A strict tame degree bound using one additional ordinary fixed place -/
open TauCeti
open scoped IntermediateField IsMulCommutative
namespace IgusaDegreeDescent
noncomputable section
variable {k F L : Type*} [Field k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [IsAbelianGalois F L]

private theorem fixed_subgroup_bound (hL : IsFunctionField k L) (x : L) (ht : Transcendental k x)
    (hx : x ∉ Set.range (algebraMap F L)) (G : Subgroup (L ≃ₐ[F] L)) (hg : ∀ a ∈ G, a x = x)
    (S : Finset (Place k L)) (htot : ∀ P ∈ S, P.IsTotallyRamified F) :
    S.card * Nat.card G ≤ 2 * Module.finrank k⟮x⟯ L := by
  let E := IntermediateField.fixedField G
  let z : E := ⟨x, (IntermediateField.mem_fixedField_iff _ _).mpr hg⟩
  let f := IsScalarTower.toAlgHom k E L
  have h := intermediate_tame_bound E hL.of_isAlgebraic_top z
    ((not_congr (isAlgebraic_algHom_iff f f.injective)).mp ht) (by
      rintro ⟨a,ha⟩
      exact hx ⟨a,congrArg (fun w : E => (w : L)) ha⟩) S htot
  rwa [show Module.finrank E L = Nat.card G from IntermediateField.finrank_fixedField_eq_card G] at h

/-- At the totally ramified places, invariance under the involution gives even
coincidence orders. An ordinary fixed place for any lift with the same action
on the function makes the lower bound strict. -/
theorem strict_tame_degree_of_extra_fixed (hL : IsFunctionField k L) {x : L} (ht : Transcendental k x)
    (hx : x ∉ Set.range (algebraMap F L)) (τ σ : L ≃ₐ[F] L) (htau : orderOf τ = 2)
    (htx : τ x = x) (hσ₁ : σ ≠ 1) (hστ : σ ≠ τ)
    (γ : L ≃ₐ[k] L) (hγ : γ x = σ x)
    (S : Finset (Place k L)) (htot : ∀ P ∈ S, P.IsTotallyRamified F)
    (Q : Place k L) (hQ : Q ∉ S) (hfix : γ • Q = Q) :
    S.card < Module.finrank k⟮x⟯ L := by
  classical
  by_cases hm : σ x = x
  · let G := MulAction.stabilizer (L ≃ₐ[F] L) x
    have H := fixed_subgroup_bound hL x ht hx G (fun _ h => h) S htot
    have hτ₁ : τ ≠ 1 := by rintro rfl; simp at htau
    let a : G := ⟨τ,htx⟩
    let b : G := ⟨σ,hm⟩
    have ha : a ≠ 1 := fun h => hτ₁ (congrArg Subtype.val h)
    have hb : b ≠ 1 := fun h => hσ₁ (congrArg Subtype.val h)
    have hba : b ≠ a := fun h => hστ (congrArg Subtype.val h)
    have hcard : 3 ≤ Nat.card G := by
      let _ := Fintype.ofFinite G
      have hh := Finset.card_le_univ ({b,a,1} : Finset G)
      simpa [hba,hb,ha,Nat.card_eq_fintype_card] using hh
    have hle := Nat.mul_le_mul_left S.card hcard
    have _ := hL.finiteDimensional_adjoin ht
    have hp : 0 < Module.finrank k⟮x⟯ L := Module.finrank_pos
    omega
  · let E := IntermediateField.fixedField (Subgroup.zpowers τ)
    have hd : Module.finrank E L = 2 := (IntermediateField.finrank_fixedField_eq_card _).trans
      ((Nat.card_zpowers _).trans htau)
    have hst : Subgroup.zpowers τ ≤ MulAction.stabilizer (L ≃ₐ[F] L) x := Subgroup.zpowers_le.mpr htx
    have hxE : x ∈ E := (IntermediateField.mem_fixedField_iff _ _).mpr (fun a ha => hst ha)
    have hyE : σ x ∈ E := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro a ha
      have hh := congrArg (fun b : L ≃ₐ[F] L => b x) (mul_comm a σ)
      exact hh.trans (congrArg σ (hst ha : a x = x))
    apply strict_degree_of_double_and_simple hL (σ.restrictScalars k) ht hm S Q hQ
    · intro P hP
      have h := Place.eq_of_isTotallyRamified k F (htot P hP) (Place.restrict_smul σ P)
      have hc := coincidenceOrder_of_fixed P (σ.restrictScalars k) ht.ne_zero hm h
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)
      have he := (totalRamification_in_tower E P (htot P hP)).1
      have H := coincidenceOrder_pullback (k := k) (E := E) P (⟨x,hxE⟩ : E) (⟨σ x,hyE⟩ : E)
      rw [show P.ramificationIdx E = 2 from he.trans hd, Nat.cast_ofNat] at H
      change coincidenceOrder P x (σ x) = 2 * _ at H
      change 1 ≤ coincidenceOrder P x (σ x) at hc
      change 2 ≤ coincidenceOrder P x (σ x)
      omega
    · change 1 ≤ coincidenceOrder Q x (σ x)
      rw [← hγ]
      exact coincidenceOrder_of_fixed Q γ ht.ne_zero (hγ ▸ hm) hfix
        (Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hL)

#print axioms strict_tame_degree_of_extra_fixed
end
end IgusaDegreeDescent
