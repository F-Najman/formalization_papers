import IgusaArithmeticBasisChange
import IgusaArithmeticClosedImage
import IgusaArithmeticCompositeBasis
import IgusaArithmeticOrbitExistence

/-! # The finite and adelic arithmetic index over algebraically closed constants -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve IgusaGonality IgusaAllTame IgusaAuxiliaryCurve
open scoped MatrixGroups PadicInt WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500

attribute [local instance] Classical.decEq

variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [IsGalois F L]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)

private abbrev μ := moduliAdelicAction (L := L) (p := p) E hE
private abbrev ρ := geometricAdelicAction (L := L) (p := p) E hE

private instance levelNeZero (M : IgusaAdelic.Level p) : NeZero M.N := ⟨M.pos.ne'⟩

private abbrev BType (M : ℕ) :=
  Module.Basis (Fin 2) (ZMod M) (AddSubgroup.torsionBy (E⁄L).toAffine.Point (M : ℤ))

private def finiteBasisConjugation (M : IgusaAdelic.Level p) (B : BType (L := L) E M.N) :
    LevelGroup p M.e M.N ≃* LevelGroup p M.e M.N :=
  (MulEquiv.refl _).prodCongr (tameBasisConjugation (tameCompositeBasis E M) B)

omit [IsGalois F L] [CharP k p] in
private theorem orientedFiniteAction_eq (M : IgusaAdelic.Level p) (B : BType (L := L) E M.N)
    (hN : (M.N : L) ≠ 0) :
    arithmeticOrientedLevelAction (p := p) E hE B hN M.e =
      (finiteBasisConjugation E M B).toMonoidHom.comp ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)) := by
  ext1 σ
  apply Prod.ext
  · change (ordinaryVerschiebungAction E.toEllipticCurveGeom p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) M.e
      (isGeometricallyOrdinary_of_transcendental_j (p := p) E hE) σ)⁻¹ =
        (PadicInt.unitsToZModPow M.e) ((ρ (L := L) E hE σ).1⁻¹)
    rw [map_inv]
    exact congrArg Inv.inv (geometricAdelicAction_reduction_wild E hE M σ).symm
  · change geometricTameAction (k := k) E M.N B hN σ =
      tameBasisConjugation (tameCompositeBasis E M) B ((IgusaAdelic.reduction M (ρ (L := L) E hE σ)).2)
    rw [geometricAdelicAction_reduction_tame E M hE hN σ]
    exact geometricTameAction_changeBasis E hN (tameCompositeBasis E M) B σ

omit [Fact p.Prime] in
private theorem level_eq {M R : IgusaAdelic.Level p} (he : R.e = M.e) (hN : R.N = M.N) :
    R = M := by
  cases M
  cases R
  cases he
  cases hN
  rfl

omit [Fact p.Prime] in
private theorem tameReduction_bijective_of_eq {e N M : ℕ} (h : N ∣ M) (heq : M = N) :
    Function.Bijective (IgusaGonality.tameReduction p e h) := by
  subst M
  have hh : ZMod.castHom h (ZMod N) = RingHom.id _ := Subsingleton.elim _ _
  rw [IgusaGonality.tameReduction, hh, Matrix.SpecialLinearGroup.map_id]
  exact Function.bijective_id

private theorem finite_index_bound_of_fine (M : IgusaAdelic.Level p) (h4 : 4 ≤ M.N)
    (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d) :
    ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range.index ≤
      (24 * (p ^ 2 + 1) * d) / (p - 1) := by
  let D := presentationLevel p M.N
  let T := presentationMark k p M.N M.pos M.tame
  have hDN : D = M.N := ite_eq_left (show 3 ≤ M.N by omega)
  have hMD : M.N ∣ D := by rw [hDN]
  have hD0 : 0 < D := by simpa only [hDN] using M.pos
  have hDt : ¬ p ∣ D := by simpa only [hDN] using M.tame
  let R : IgusaAdelic.Level p := ⟨M.e, D, hD0, hDt⟩
  have hRM : R = M := level_eq rfl hDN
  let : NeZero D := ⟨hD0.ne'⟩
  have hD : (D : L) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero (algebraMap k L)).mpr T.tame
  have hD4 : 4 ≤ D := by simpa only [hDN] using h4
  obtain ⟨B, a, ha, hj, horbit⟩ :=
    exists_arithmeticPresentationOrbit (L := L) (p := p) (N := M.N) E hE M.pos M.tame hD4 M.e
  let ψ := arithmeticOrientedLevelAction (p := p) E hE B hD M.e
  let r := IgusaGonality.tameReduction p M.e hMD
  have H := IgusaPoonen.image_index_bound M.pos M.tame (r.comp ψ) hF hd
    (modularQuotientFieldDescendOfNonconstantJ M.pos M.tame hMD M.e (r.comp ψ) a ha hj
      (fun σ ↦ ⟨(ψ σ)⁻¹, ⟨σ⁻¹, congrArg r (map_inv ψ σ)⟩, horbit σ⟩))
  have hi : (r.comp ψ).range.index = ψ.range.index := by
    rw [MonoidHom.range_comp, Subgroup.index_map_of_bijective (tameReduction_bijective_of_eq hMD hDN)]
  have he : ψ = (finiteBasisConjugation E R B).toMonoidHom.comp
      ((IgusaAdelic.reduction R).comp (μ (L := L) E hE)) :=
    orientedFiniteAction_eq E hE R B hD
  rw [hi, he, MonoidHom.range_comp,
    Subgroup.index_map_of_bijective (finiteBasisConjugation E R B).bijective, hRM] at H
  exact H

omit [IsGalois F L] [CharP k p] in
private theorem finite_comap_le_of_refinement {M R : IgusaAdelic.Level p}
    (he : M.e ≤ R.e) (hd : M.N ∣ R.N) :
    ((IgusaAdelic.reduction R).comp (μ (L := L) E hE)).range.comap (IgusaAdelic.reduction R) ≤
      ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range.comap (IgusaAdelic.reduction M) := by
  rintro x ⟨σ, hσ⟩
  change IgusaAdelic.reduction R (μ (L := L) E hE σ) = IgusaAdelic.reduction R x at hσ
  refine ⟨σ, ?_⟩
  change IgusaAdelic.reduction M (μ (L := L) E hE σ) = IgusaAdelic.reduction M x
  rw [← IgusaAdelic.reduction_compatible he hd (μ (L := L) E hE σ),
    ← IgusaAdelic.reduction_compatible he hd x, hσ]

/-- Every finite reduction of the arithmetic image has the paper's index bound.
The proof uses the actual Galois orbit of a fine marking of the elliptic curve. -/
theorem orientedFiniteAction_index_bound (M : IgusaAdelic.Level p)
    (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d) :
    ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range.index ≤
      (24 * (p ^ 2 + 1) * d) / (p - 1) := by
  let q := (p + 1) ^ 2
  have hq : 4 ≤ q := by
    have := (Fact.out : p.Prime).two_le
    simp only [q, pow_two]
    nlinarith
  have ht : ¬ p ∣ q := by
    intro h
    have hp := (Fact.out : p.Prime)
    have h' := hp.dvd_of_dvd_pow h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr h')
  let R : IgusaAdelic.Level p := ⟨M.e, M.N * q, Nat.mul_pos M.pos (by omega),
    fun h ↦ ((Fact.out : p.Prime).dvd_mul.mp h).elim M.tame ht⟩
  have hR : 4 ≤ R.N := by
    change 4 ≤ M.N * q
    exact hq.trans (Nat.le_mul_of_pos_left _ M.pos)
  have hle := finite_comap_le_of_refinement (L := L) E hE (M := M) (R := R) le_rfl (dvd_mul_right _ _)
  let : NeZero (p ^ R.e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : (((IgusaAdelic.reduction R).comp (μ (L := L) E hE)).range.comap
      (IgusaAdelic.reduction R)).FiniteIndex := inferInstance
  have hi := Subgroup.index_antitone hle
  rw [Subgroup.index_comap_of_surjective _ (IgusaAdelic.reduction_surjective M),
    Subgroup.index_comap_of_surjective _ (IgusaAdelic.reduction_surjective R)] at hi
  exact hi.trans (finite_index_bound_of_fine (L := L) E hE R hR hF hd)

/-- Over algebraically closed constants the actual elliptic adelic Galois
image satisfies Remark 7.7(c)'s index bound. -/
theorem geometricAdelicAction_index_bound
    (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d) :
    (ρ (L := L) E hE).range.FiniteIndex ∧ (ρ (L := L) E hE).range.index ≤ (24 * (p ^ 2 + 1) * d) / (p - 1) := by
  let U (M : IgusaAdelic.Level p) :=
    ((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range.comap (IgusaAdelic.reduction M)
  have hf (M : IgusaAdelic.Level p) : (U M).FiniteIndex := by
    let : NeZero (p ^ M.e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    dsimp only [U]
    infer_instance
  have hb (M : IgusaAdelic.Level p) : (U M).index ≤ (24 * (p ^ 2 + 1) * d) / (p - 1) := by
    change (((IgusaAdelic.reduction M).comp (μ (L := L) E hE)).range.comap (IgusaAdelic.reduction M)).index ≤ _
    rw [Subgroup.index_comap_of_surjective _ (IgusaAdelic.reduction_surjective M)]
    exact orientedFiniteAction_index_bound (L := L) E hE M hF hd
  have hc : IsClosed ((μ (L := L) E hE).range : Set (IgusaAdelic.S p)) := by
    change IsClosed (((invertWildCoordinate p).toMulEquiv.toMonoidHom.comp (ρ (L := L) E hE)).range :
      Set (IgusaAdelic.S p))
    rw [MonoidHom.range_comp, Subgroup.coe_map]
    exact (invertWildCoordinate p).toHomeomorph.isClosed_image.mpr
      (geometricAdelicAction_range_isClosed (L := L) E hE)
  obtain ⟨M, hM⟩ := IgusaPoonen.exists_eq_iInf_of_directed_of_index_le U
    (IgusaAdelic.reduction_image_comaps_directed (μ (L := L) E hE)) hf hb
  have hμ : (μ (L := L) E hE).range = U M :=
    (IgusaAdelic.range_eq_iInf_reduction (μ (L := L) E hE) hc).trans hM
  have hi : (μ (L := L) E hE).range.index = (ρ (L := L) E hE).range.index := by
    change ((invertWildCoordinate p).toMulEquiv.toMonoidHom.comp (ρ (L := L) E hE)).range.index =
      (ρ (L := L) E hE).range.index
    rw [MonoidHom.range_comp, Subgroup.index_map_of_bijective (invertWildCoordinate p).bijective]
  have H : (μ (L := L) E hE).range.FiniteIndex ∧
      (μ (L := L) E hE).range.index ≤ (24 * (p ^ 2 + 1) * d) / (p - 1) := by
    rw [hμ]
    exact ⟨hf M, hb M⟩
  simpa only [Subgroup.finiteIndex_iff, hi] using H

/-- The arithmetic image intersected with S over algebraically closed constants,
with the degree of the given extension of the rational function field. -/
theorem arithmeticAdelic_intersection_index
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    {d : ℕ} (hd : Module.finrank (RatFunc k) F ≤ d) :
    let I := (arithmeticAdelicAction (L := L) E (p := p) hE).range.comap (adelicInclusion p)
    I.FiniteIndex ∧ I.index ≤ (24 * (p ^ 2 + 1) * d) / (p - 1) := by
  dsimp only
  rw [arithmeticAdelic_intersection_eq_geometric]
  have hRat : IsFunctionField k (RatFunc k) := isFunctionField_iff_functionField.mpr inferInstance
  have hg := gonality_le_finrank_mul_gonality (F' := F) hRat
  rw [gonality_ratFunc, mul_one] at hg
  exact geometricAdelicAction_index_bound (L := L) E hE hRat.finite_extension (hg.trans hd)

#print axioms orientedFiniteAction_index_bound
#print axioms geometricAdelicAction_index_bound
#print axioms arithmeticAdelic_intersection_index

end
end IgusaArithmetic
