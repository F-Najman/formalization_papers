import IgusaExtraFixedPlace
import IgusaPureResidueBound

/-! # From an ordinary elliptic fixed point to the strict pure Igusa bound -/
open TauCeti AlgebraicGeometry TauCeti.AlgebraicGeometry
open IgusaGonality IgusaMarkedTower IgusaAllTame IgusaAuxiliaryCurve IgusaModularDegree IgusaSchweizer
open scoped MatrixGroups IntermediateField
namespace IgusaMarkedTower.Mark
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {K : Type} [Field K] [IsAlgClosed K] {p M : ℕ} [Fact p.Prime] [CharP K p]
    [NeZero M] (T : Mark K p M)

/-- A fixed point with DVR stalk gives a fixed place for the function-field action. -/
theorem joint_place_fixed_of_point_fixed (n : ℕ) (g : LevelGroup p (n+1) M) (x : T.positive n)
    [IsDiscreteValuationRing ((T.positive n).presheaf.stalk x)] (hx : T.jointMap T.stable n g x = x) :
    T.jointFieldAction T.stable n g • (T.positive n).toPlace (k := K) x = (T.positive n).toPlace (k := K) x := by
  let X := T.positive n
  let σ := T.jointFieldAction T.stable n g
  let f := (T.jointIso T.stable n g).hom
  let P := X.toPlace (k := K) x
  change σ • P = P
  apply Place.eq_of_integers_le
  intro z hz
  have h := (Place.mem_integers_smul_iff σ P).mp hz
  have h' : ∃ a : X.presheaf.stalk (f x), algebraMap (X.presheaf.stalk (f x)) X.functionField a = σ.symm z := by
    rw [show f x = x from hx]
    exact (X.mem_toPlace_integers_iff_exists_stalk (k := K) x _).mp h
  obtain ⟨a,ha⟩ := h'
  have he := f.functionFieldMap_algebraMap_mem_toPlace_integers (k := K) x a
  rw [ha] at he
  exact σ.apply_symm_apply z ▸ (show σ (σ.symm z) ∈ P.integers from he)

/-- An ordinary place fixed by a non-sign diamond operator together with a tame
change of marking. The centre distinguishes it from all supersingular marks. -/
def HasOrdinaryDiamond : Prop :=
  ∃ (u : (ZMod (p^1))ˣ) (s : SL(2,ZMod M)) (x : T.positive 0)
    (_ : IsDiscreteValuationRing ((T.positive 0).presheaf.stalk x)), u ≠ 1 ∧ u ≠ -1 ∧
    (∀ z : T.SupersingularPointsOn, T.inclusion (T.projection 0 x) ≠ z.val) ∧
    T.jointFieldAction T.stable 0 (u,s) • (T.positive 0).toPlace (k := K) x =
      (T.positive 0).toPlace (k := K) x

theorem first_pure_strict_of_ordinary_diamond (hp : 2 < p) (h : T.HasOrdinaryDiamond) :
    p-1 < 24 * gonality K (T.pureField 0) := by
  obtain ⟨u,s,q,iq,hu₁,huτ,hq,hfix⟩ := h
  let L := (T.positive 0).functionField
  let F := T.baseImage 0
  let _ : FiniteDimensional F L := Module.finite_of_finrank_pos ((T.baseImage_degree 0).trans_gt
    (Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)))
  let _ : IsAbelianGalois F L := T.abelian_baseImage 0
  let ρ := T.jointFieldAction T.stable 0
  let η := T.jointBaseUnit 0
  let τ := η (-1)
  let σ := η u
  let γ := ρ (u,s)
  have htau : orderOf τ = 2 := by
    change orderOf (η (-1)) = 2
    rw [orderOf_injective _ (T.jointBaseUnit_injective 0)]
    apply orderOf_eq_prime
    · simp [sq]
    · intro he
      have hh := congrArg (fun v : (ZMod (p^1))ˣ => (v : ZMod (p^1))) he
      have h : (-1 : ZMod (p^1)) = 1 := hh
      rcases ZMod.neg_one_eq_one_iff.mp h with h | h <;> simp_all
  obtain ⟨z,ht,hg⟩ := exists_finrank_adjoin_eq_gonality (T.pureField_isFunctionField 0)
  have htr := (not_congr (isAlgebraic_algHom_iff (T.pureField 0).val (T.pureField 0).val.injective)).mpr ht
  have hd := degree_pullback (T.pureField 0).val z
  rw [IntermediateField.fieldRange_val,T.pureField_finrank 0 (by simpa using hp),hg] at hd
  change Module.finrank K⟮z.val⟯ L = gonality K (T.pureField 0) * (2 * principalIndex M) at hd
  have hpos : 0 < principalIndex M := by simpa [signs_index T.fine] using (signs p 0 M).index_pos
  apply Nat.lt_of_mul_lt_mul_right (a := principalIndex M)
  by_cases hb : z.val ∈ F
  · let _ : FiniteDimensional K⟮z.val⟯ L := (T.oneVariable 0).finiteDimensional_adjoin (y := z.val) htr
    have H := IntermediateField.finrank_le_of_le_left
      (IntermediateField.adjoin_simple_le_iff.mpr (T.pure_and_base_mem_j 0 z hb))
    rw [positiveJ_degree,tameJ_degree, pow_one, Nat.totient_prime (Fact.out : p.Prime)] at H
    have hgpos := gonality_pos (T.pureField_isFunctionField 0)
    nlinarith
  · have htx : τ z.val = z.val := by
      apply (IntermediateField.mem_fixedField_iff _ _).mp z.property
      refine ⟨(-1,1), ?_, rfl⟩
      change tameReduction p 1 (one_dvd M) (-1,1) ∈ signs p 1 1
      let _ : Subsingleton SL(2,ZMod 1) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
      exact (show tameReduction p 1 (one_dvd M) (-1,1) = diagonalSign p 1 1 from
        Prod.ext rfl (Subsingleton.elim _ _)) ▸ Subgroup.mem_zpowers _
    have hγ : γ z.val = σ z.val := by
      change ρ (u,s) z.val = ρ (u,1) z.val
      rw [show (u,s) = (u,1) * (1,s) by simp, map_mul, AlgEquiv.mul_apply,
        (T.mem_pureField_iff 0 z.val).mp z.property s]
    let Q := (T.positive 0).toPlace (k := K) q
    obtain ⟨S,hS,hP,hC⟩ := T.first_ramified_places_centres
    have hn : Q ∉ S := by
      intro hi
      obtain ⟨v,x,i,hx,hv⟩ := hC Q hi
      exact hq v ((congrArg (fun y => T.inclusion (T.projection 0 y)) (toPlace_eq_iff.mp hx)).symm.trans hv)
    have hσ₁ : σ ≠ 1 := fun hh => hu₁ ((T.jointBaseUnit_injective 0) (hh.trans (map_one η).symm))
    have hστ : σ ≠ τ := fun hh => huτ ((T.jointBaseUnit_injective 0) hh)
    have H := IgusaDegreeDescent.strict_tame_degree_of_extra_fixed (x := z.val) (T.oneVariable 0) htr
      (by rintro ⟨a,ha⟩; apply hb; exact ha ▸ a.property) τ σ htau htx hσ₁ hστ γ hγ S hP Q hn hfix
    have hh := hS ▸ H.trans_eq hd
    have hc := exact_component_mass T
    nlinarith

#print axioms first_pure_strict_of_ordinary_diamond
end
end IgusaMarkedTower.Mark
