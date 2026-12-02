import IgusaArithmeticFiniteIndex
import IgusaArithmeticTameRestriction
import IgusaArithmeticWildBaseChange
import IgusaArithmeticImageTransfer

/-! # The arithmetic index bound of Remark 7.7(c) for arbitrary constants -/
open TauCeti AlgebraicGeometry
open scoped MatrixGroups PadicInt WeierstrassCurve
namespace IgusaArithmetic
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
section Transfer
variable {k C F G L U : Type} [Field k] [Field C] [IsAlgClosed C] [Field F] [Field G]
    [Field L] [IsSepClosed L] [Field U] [IsSepClosed U]
    [Algebra k F] [Algebra F L] [IsGalois F L] [Algebra F G] [Algebra G U] [Algebra F U]
    [IsScalarTower F G U] [Algebra L U] [IsScalarTower F L U] [IsGalois G U]
    [Algebra C G] [Algebra C U] [IsScalarTower C G U]
variable {p : ℕ} [Fact p.Prime] [CharP F p] [CharP C p] [CharP G p]
variable (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)
    (hj : Transcendental C (E⁄G).j)

include hj U in
/-- The absolute image over the original constants contains, up to simultaneous
Tate-basis conjugacy, the geometric image over the enlarged constant field. -/
theorem arithmetic_intersection_bound_from_geometric (hG : IsFunctionField C G) {d : ℕ}
    (hd : gonality C G ≤ d) :
    let I := (arithmeticAdelicAction (L := L) E (p := p) hE).range.comap (adelicInclusion p)
    I.FiniteIndex ∧ I.index ≤ (24*(p^2+1)*d)/(p-1) := by
  let ρ := geometricAdelicAction (L := U) (E⁄G) (p := p) hj
  let η := arithmeticAdelicAction (L := L) E (p := p) hE
  obtain ⟨hi,hb⟩ := geometricAdelicAction_index_bound (L := U) (p := p) (E⁄G) hj hG hd
  obtain ⟨c,hc⟩ := tamePadicAction_all_baseChange_of_restriction (L := L) (G := G) (U := U) E p
  let A (q : IgusaAdelic.PrimeAway p) := (c ⟨⟨q.val,q.property.1⟩,q.property.2⟩)⁻¹
  apply arithmetic_intersection_bound_of_geometric_lifts ρ η hi hb A
  intro τ
  let t := τ.restrictScalars F
  let σ := t.restrictNormal L
  have H (a : L) : τ (algebraMap L U a) = algebraMap L U (σ a) := (t.restrictNormal_commutes L a).symm
  refine ⟨σ,?_,?_⟩
  · have h₀ := isGeometricallyOrdinary_of_transcendental_j (p := p) E hE
    have h₁ := isGeometricallyOrdinary_of_transcendental_j (p := p) (E⁄G) hj
    exact (ordinaryVerschiebungPadicAction_of_restriction E.toEllipticCurveGeom p
      (Scheme.natCast_spec_eq_zero (p := p) (CommRingCat.of F)) h₀ σ t H).trans
      (ordinaryVerschiebungPadicAction_of_baseChange E p h₀ h₁ τ).symm
  · intro q
    let i : {q : Nat.Primes // (q : ℕ) ≠ p} := ⟨⟨q.val,q.property.1⟩,q.property.2⟩
    have h := hc σ τ H i
    change tamePadicAction E q.val _ σ = (c i)⁻¹ *
      Matrix.SpecialLinearGroup.toGL (tamePadicSLAction (k := C) (E⁄G) q.val _ τ) * ((c i)⁻¹)⁻¹
    rw [toGL_tamePadicSLAction, inv_inv]
    change tamePadicAction E i.val _ σ = (c i)⁻¹ * tamePadicAction (E⁄G) i.val _ τ * c i
    rw [h]; group
end Transfer

section Absolute
variable {k F L : Type} [Field k] [Field F] [Field L] [IsSepClosed L]
    [Algebra k F] [Algebra F L] [IsGalois F L]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [CharP F p]

/-- For every constant field in characteristic p and every nonisotrivial elliptic
curve over an extension of k(t) of degree at most d, the intersection of its
absolute Galois image with S has index at most ⌊24(p²+1)d/(p−1)⌋. -/
theorem remark_7_7_c (E : WeierstrassCurve F) [E.IsElliptic] (hE : Transcendental k E.j)
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    {d : ℕ} (hd : Module.finrank (RatFunc k) F ≤ d) :
    let I := (arithmeticAdelicAction (L := L) E (p := p) hE).range.comap (adelicInclusion p)
    I.FiniteIndex ∧ I.index ≤ (24*(p^2+1)*d)/(p-1) := by
  let Ω := AlgebraicClosure F
  let C := algebraicClosure k Ω
  let G := constantCompositum F C Ω
  let _ := constantCompositumAlgebra F C Ω
  let U := SeparableClosure G
  let _ : Algebra F U := ((algebraMap G U).comp (algebraMap F G)).toAlgebra
  let _ : IsScalarTower F G U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra C U := ((algebraMap G U).comp (algebraMap C G)).toAlgebra
  let _ : IsScalarTower C G U := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsSepClosed U := inferInstanceAs (IsSepClosed (SeparableClosure G))
  let embedding : L →ₐ[F] U := IsSepClosed.lift (K := F) (L := L) (M := U)
  let _ : Algebra L U := embedding.toRingHom.toAlgebra
  let _ : IsScalarTower F L U := IsScalarTower.of_algebraMap_eq fun a => (embedding.commutes a).symm
  let _ : CharP C p := charP_of_injective_algebraMap (algebraMap k C).injective p
  let _ : CharP G p := charP_of_injective_algebraMap (algebraMap F G).injective p
  obtain ⟨hC,hG,hg,hj⟩ := geometricConstantField_data (Ω := Ω) E hE
  let _ : IsAlgClosed C := hC
  exact arithmetic_intersection_bound_from_geometric (L := L) (U := U) E hE hj hG (hg.trans hd)
end Absolute

#print axioms arithmetic_intersection_bound_from_geometric
#print axioms remark_7_7_c
end
end IgusaArithmetic
