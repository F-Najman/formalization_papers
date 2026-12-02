import IgusaFirstRamifiedPlaces
import IgusaPureQuotientBound

/-! # The bound at exponent one for proper quotients of the pure Igusa curve -/
open TauCeti AlgebraicGeometry IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve
open IgusaModularDegree IgusaSchweizer
open scoped MatrixGroups IntermediateField

namespace IgusaMarkedTower.Mark
noncomputable section
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

theorem pure_and_base_mem_j (n : ℕ) (z : T.pureField n) (hz : z.val ∈ T.baseImage n) :
    z.val ∈ K⟮positiveJ T n⟯ := by
  rw [positiveJ_fixedField, IntermediateField.mem_fixedField_iff]
  rintro _ ⟨⟨u,s⟩,rfl⟩
  let ρ := T.jointFieldAction T.stable n
  have ha := T.joint_unit_fixes_base n u ⟨z.val,hz⟩
  change ρ (u,s) z.val = z.val
  rw [show (u,s) = (u,1) * (1,s) by simp, map_mul, AlgEquiv.mul_apply,
    (T.mem_pureField_iff n z.val).mp z.2 s]
  exact ha

private local instance slOneSubsingleton : Subsingleton SL(2,ZMod 1) :=
  ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩

/-- The subfield of the fine modular function field belonging to a pure quotient. -/
abbrev pureSubgroupField (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 1)) :=
  T.jointFixed T.stable n (H.comap (tameReduction p (n+1) (one_dvd M)))

abbrev firstPureInvariants := T.pureSubgroupField 0

theorem pureSubgroup_degree_index (n : ℕ) (H : Subgroup (LevelGroup p (n+1) 1))
    (hH : diagonalSign p (n+1) 1 ∈ H) :
    Module.finrank (T.pureSubgroupField n H) (T.positive n).functionField * H.index =
      (p^(n+1)).totient * principalIndex M := by
  let _ : NeZero (p^(n+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let ρ := T.jointFieldAction T.stable n
  let J := H.comap (tameReduction p (n+1) (one_dvd M))
  have hmem : diagonalSign p (n+1) M ∈ J := (diagonalSign_mem_comap_tameReduction _ _).mpr hH
  have hker : ρ.ker ≤ J := (T.joint_kernel n) ▸ Subgroup.zpowers_le.mpr hmem
  have hcard : Nat.card ρ.ker = 2 := by dsimp only [ρ]; rw [T.joint_kernel, signs_card T]
  have h := fixedField_degree_mul_index ρ J hker hcard (card_igusa_level_group (p := p) (e := n+1) Fact.out T.fine)
  change Module.finrank (T.pureSubgroupField n H) _ * J.index = _ at h
  exact (show J.index = H.index from tameReduction_index_comap _ _) ▸ h

/-- A nonconstant function on a first-level quotient either has degree at least
the j-degree or sees at least half the supersingular j-mass. -/
theorem first_quotient_alternative (H : Subgroup (LevelGroup p 1 1))
    (hH : diagonalSign p 1 1 ∈ H) :
    H.index ≤ gonality K (T.firstPureInvariants H) ∨ p-1 ≤ 24 * gonality K (T.firstPureInvariants H) := by
  let L := (T.positive 0).functionField
  let F := T.baseImage 0
  let A := T.firstPureInvariants H
  have hprod := T.pureSubgroup_degree_index 0 H hH
  have hphi : (p^1).totient = p-1 := by simp [Nat.totient_prime (Fact.out : p.Prime)]
  rw [hphi] at hprod
  have hA : IsFunctionField K A := (quotientField T (one_dvd M) 1 H).isFunctionField
  obtain ⟨z,ht,hg⟩ := exists_finrank_adjoin_eq_gonality hA
  have hz : z.val ∈ T.pureField 0 :=
    IntermediateField.fixedField_le (Subgroup.map_mono (Subgroup.comap_mono (Subgroup.zpowers_le.mpr hH))) z.property
  let y : T.pureField 0 := ⟨z.val,hz⟩
  have htr := (not_congr (isAlgebraic_algHom_iff A.val A.val.injective)).mpr ht
  have hf := degree_pullback A.val z
  rw [IntermediateField.fieldRange_val,hg] at hf
  change Module.finrank K⟮z.val⟯ L = gonality K A * Module.finrank A L at hf
  have hpos : 0 < principalIndex M := by simpa [signs_index T.fine] using (signs p 0 M).index_pos
  have hp := (Fact.out : p.Prime).one_lt
  let D := (p-1)*principalIndex M
  have hD : 0 < D := Nat.mul_pos (Nat.sub_pos_of_lt hp) hpos
  have hdeg : Module.finrank K⟮z.val⟯ L * H.index = gonality K A * D := by
    rw [hf, mul_assoc,hprod]
  by_cases hb : z.val ∈ F
  · left
    let _ : FiniteDimensional K⟮z.val⟯ L := (T.oneVariable 0).finiteDimensional_adjoin (y := z.val) htr
    have h := IntermediateField.finrank_le_of_le_left
      (IntermediateField.adjoin_simple_le_iff.mpr (T.pure_and_base_mem_j 0 y hb))
    change Module.finrank K⟮positiveJ T 0⟯ L ≤ Module.finrank K⟮z.val⟯ L at h
    rw [positiveJ_degree,tameJ_degree, hphi, mul_comm] at h
    change D ≤ Module.finrank K⟮z.val⟯ L at h
    apply Nat.le_of_mul_le_mul_right _ hD
    rw [mul_comm H.index, ← hdeg]
    exact Nat.mul_le_mul_right _ h
  · right
    let _ : FiniteDimensional F L := Module.finite_of_finrank_pos ((T.baseImage_degree 0).trans_gt
      (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)))
    let _ : IsAbelianGalois F L := T.abelian_baseImage 0
    let η : LevelGroup p 1 1 →* (L ≃ₐ[F] L) := (T.jointBaseUnit 0).comp (MonoidHom.fst _ _)
    have hη : Function.Injective η := fun a b h => Prod.ext (T.jointBaseUnit_injective 0 h) (Subsingleton.elim _ _)
    let E := IntermediateField.fixedField (H.map η)
    have hE : Module.finrank E L = Nat.card H := (IntermediateField.finrank_fixedField_eq_card _).trans
      (Nat.card_congr (H.equivMapOfInjective η hη).symm.toEquiv)
    have he : z.val ∈ E := by
      rw [IntermediateField.mem_fixedField_iff]
      rintro _ ⟨a,ha,rfl⟩
      apply (IntermediateField.mem_fixedField_iff _ _).mp z.property
      refine ⟨(a.1,1), ?_, rfl⟩
      change tameReduction p 1 (one_dvd M) (a.1,1) ∈ H
      exact (show tameReduction p 1 (one_dvd M) (a.1,1) = a from Prod.ext rfl (Subsingleton.elim _ _)) ▸ ha
    let x : E := ⟨z.val,he⟩
    let ψ := IsScalarTower.toAlgHom K E L
    have hx : Transcendental K x := (not_congr (isAlgebraic_algHom_iff ψ ψ.injective)).mp htr
    obtain ⟨S,hS,hP⟩ := T.first_ramified_places
    have b := IgusaDegreeDescent.intermediate_tame_bound E (T.oneVariable 0).of_isAlgebraic_top x hx (by
      rintro ⟨a,ha⟩
      exact hb ((congrArg (fun w : E => (w : L)) ha) ▸ a.property)) S hP
    change S.card * Module.finrank E L ≤ 2 * Module.finrank K⟮z.val⟯ L at b
    rw [hS,hE] at b
    have hc : Nat.card H * H.index = p-1 :=
      H.card_mul_index.trans ((IgusaPoonen.pure_card_levelGroup p 1).trans hphi)
    apply Nat.le_of_mul_le_mul_right _ hD
    calc
      (p-1)*D = 12 * (T.supersingularCount * Nat.card H) * H.index := by
        rw [show 12 * (T.supersingularCount * Nat.card H) * H.index =
          (Nat.card H * H.index) * (12*T.supersingularCount) by ring, hc,exact_component_mass]
      _ ≤ 12 * (2 * Module.finrank K⟮z.val⟯ L) * H.index := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)
      _ = 24 * gonality K A * D := by rw [show 12*(2*_) * H.index = 24*(Module.finrank K⟮z.val⟯ L * H.index) by ring, hdeg]; ring
end
end IgusaMarkedTower.Mark

namespace IgusaPoonen
noncomputable section
variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]

/-- At exponent one every quotient by a subgroup larger than the signs
satisfies the strict bound, also at primes congruent to one modulo 24. -/
theorem pureIgusa_gonality_bound_of_first_large_subgroup
    (H : Subgroup (LevelGroup p 1 1)) (hH : diagonalSign p 1 1 ∈ H) (hsize : 2 < Nat.card H) :
    H.index < 12 * pureQuotientGonality K p 1 H := by
  let _ : NeZero (presentationLevel p 1) := ⟨by have := four_le_presentationLevel_of_small (p := p) (by decide : 1 ≤ 2); omega⟩
  let T := purePresentation K p
  have he := (quotientCurveFunctionField T (one_dvd _) 1 H).gonality_eq
  change pureQuotientGonality K p 1 H = _ at he
  rw [he]
  have hh := T.first_quotient_alternative H hH
  have hc : Nat.card H * H.index = p-1 := H.card_mul_index.trans
    ((pure_card_levelGroup p 1).trans (by simp [Nat.totient_prime (Fact.out : p.Prime)]))
  have h2 := Nat.mul_lt_mul_of_pos_right hsize H.index_pos
  have hi := H.index_pos
  rcases hh with h | h
  · change H.index ≤ gonality K (quotientField T (one_dvd _) 1 H) at h
    omega
  · change p-1 ≤ 24 * gonality K (quotientField T (one_dvd _) 1 H) at h
    omega
#print axioms pureIgusa_gonality_bound_of_first_large_subgroup
end
end IgusaPoonen
