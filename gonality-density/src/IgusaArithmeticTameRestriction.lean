import IgusaArithmeticAdelic

/-! # Tame Tate-module actions along a tower of fields -/

open TauCeti WeierstrassCurve
open scoped MatrixGroups PadicInt WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

attribute [local instance] Classical.decEq

private theorem toGL_equivariant {R V W : Type} [CommRing R] [AddCommGroup V]
    [AddCommGroup W] [Module R V] [Module R W]
    (B : Module.Basis (Fin 2) R V) (C : Module.Basis (Fin 2) R W)
    (e : V ≃ₗ[R] W) :
    ∃ c : GL (Fin 2) R, ∀ (A : V ≃ₗ[R] V) (D : W ≃ₗ[R] W),
      (∀ x, e (A x) = D (e x)) → C.toGL D = c * B.toGL A * c⁻¹ := by
  let d := C.equiv (B.map e) (Equiv.refl _)
  let c := C.toGL d
  refine ⟨c, fun A D h ↦ ?_⟩
  have hd : C.map d = B.map e := by simp [d]
  have hchange : (B.map e).toGL D = c⁻¹ * C.toGL D * c := by
    rw [show c⁻¹ * C.toGL D * c = C.toGL (d⁻¹ * D * d) by
      simp only [c, map_mul, map_inv], ← hd]
    apply Units.ext
    ext i j
    rw [Module.Basis.coe_toGL, Module.Basis.coe_toGL, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply]
    rfl
  have htransport : (B.map e).toGL D = B.toGL A := by
    apply Units.ext
    ext i j
    rw [Module.Basis.coe_toGL, Module.Basis.coe_toGL, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply]
    simp only [Module.Basis.map_apply, LinearEquiv.coe_coe, ← h, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [← htransport, hchange]
  group

section Closure

variable {F L U : Type} [Field F] [Field L] [Field U] [IsSepClosed L] [IsSepClosed U]
    [Algebra F L] [Algebra F U] [Algebra L U] [IsScalarTower F L U]
variable (E : WeierstrassCurve F) [E.IsElliptic] (q : ℕ) [Fact q.Prime]

/-- Every prime-to-characteristic torsion point over the larger field comes
from the separably closed field (L). The compatible point maps therefore
identify the actual Tate modules. -/
def tameTateModuleClosureEquiv (hq : (q : L) ≠ 0) :
    TateModule q (E⁄L).toAffine.Point ≃ₗ[ℤ_[q]] TateModule q (E⁄U).toAffine.Point := by
  let f := Affine.Point.map (W' := E) (IsScalarTower.toAlgHom F L U)
  have hU : (q : U) ≠ 0 := by
    rw [← map_natCast (algebraMap L U), map_ne_zero]
    exact hq
  letI (n : ℕ) : Finite (TateModuleLevel q (E⁄U).toAffine.Point n) :=
    (E⁄U).finite_torsionBy (by exact_mod_cast pow_ne_zero n (Fact.out : q.Prime).ne_zero)
  have hlevel (n : ℕ) : Function.Bijective (TateModule.levelMap (p := q) f n) := by
    have hinj : Function.Injective (TateModule.levelMap (p := q) f n) := by
      intro x y h
      apply Subtype.ext
      apply Affine.Point.map_injective (IsScalarTower.toAlgHom F L U) (W' := E)
      exact congrArg Subtype.val h
    apply hinj.bijective_of_nat_card_le
    rw [(E⁄L).natCard_tateModuleLevel hq, (E⁄U).natCard_tateModuleLevel hU]
  refine LinearEquiv.ofBijective (TateModule.mapLinearMap f) ⟨?_, ?_⟩
  · exact TateModule.map_injective f (fun n ↦ (hlevel n).1)
  · intro x
    exact (TateModule.mem_range_map_iff f (fun n ↦ (hlevel n).1) x).mpr
      (fun n ↦ (hlevel n).2 (TateModule.proj n x))

omit [IsSepClosed L] [IsSepClosed U] [E.IsElliptic] in
private theorem closure_pointMap_equivariant (σ : L ≃ₐ[F] L) (τ : U ≃ₐ[F] U)
    (hστ : ∀ a : L, τ (algebraMap L U a) = algebraMap L U (σ a))
    (x : (E⁄L).toAffine.Point) :
    Affine.Point.map (IsScalarTower.toAlgHom F L U) (Affine.Point.map σ.toAlgHom x) =
      Affine.Point.map τ.toAlgHom (Affine.Point.map (IsScalarTower.toAlgHom F L U) x) := by
  rw [Affine.Point.map_map, Affine.Point.map_map]
  exact congrArg (Affine.Point.map · x) (AlgHom.ext fun a ↦ (hστ a).symm)

/-- Compatible automorphisms act compatibly under the canonical identification
of the prime-to-characteristic Tate modules. -/
theorem tameTateModuleClosureEquiv_equivariant (hq : (q : L) ≠ 0)
    (σ : L ≃ₐ[F] L) (τ : U ≃ₐ[F] U)
    (hστ : ∀ a : L, τ (algebraMap L U a) = algebraMap L U (σ a))
    (x : TateModule q (E⁄L).toAffine.Point) :
    tameTateModuleClosureEquiv E q hq (E.tateModuleGaloisRepresentation q σ x) =
      E.tateModuleGaloisRepresentation q τ (tameTateModuleClosureEquiv E q hq x) := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  simp only [tameTateModuleClosureEquiv,
    WeierstrassCurve.coe_proj_tateModuleGaloisRepresentation]
  exact closure_pointMap_equivariant E σ τ hστ _

/-- The basis-change matrix is uniform in the compatible pair of automorphisms. -/
theorem tamePadicAction_of_restriction (hq : (q : L) ≠ 0) (hU : (q : U) ≠ 0) :
    ∃ c : GL (Fin 2) ℤ_[q], ∀ (σ : L ≃ₐ[F] L) (τ : U ≃ₐ[F] U),
      (∀ a : L, τ (algebraMap L U a) = algebraMap L U (σ a)) →
      tamePadicAction E q hU τ = c * tamePadicAction E q hq σ * c⁻¹ := by
  obtain ⟨c, hc⟩ := toGL_equivariant (tamePadicBasis E q hq) (tamePadicBasis E q hU)
    (tameTateModuleClosureEquiv E q hq)
  refine ⟨c, fun σ τ hστ ↦ ?_⟩
  exact hc _ _ (tameTateModuleClosureEquiv_equivariant E q hq σ τ hστ)

end Closure

section BaseChange

variable {F G U : Type} [Field F] [Field G] [Field U] [IsSepClosed U]
    [Algebra F G] [Algebra F U] [Algebra G U] [IsScalarTower F G U]
variable (E : WeierstrassCurve F) [E.IsElliptic] (q : ℕ) [Fact q.Prime]

private def pointCongr {V W : WeierstrassCurve U} (h : V = W) :
    V.toAffine.Point ≃+ W.toAffine.Point := by
  subst W
  exact AddEquiv.refl _

omit [IsSepClosed U] in
private theorem pointCongr_some {V W : WeierstrassCurve U} (h : V = W)
    (x y : U) (hp : V.toAffine.Nonsingular x y) :
    pointCongr h (.some x y hp) = .some x y
      ((congrArg (fun Z : WeierstrassCurve U ↦ Z.toAffine.Nonsingular x y) h) ▸ hp) := by
  subst W
  rfl

/-- Identify the actual Tate modules over (U) using transitivity of base change. -/
def tameTateModuleBaseChangeEquiv :
    TateModule q ((E⁄G)⁄U).toAffine.Point ≃ₗ[ℤ_[q]] TateModule q (E⁄U).toAffine.Point :=
  TateModule.mapLinearEquiv (pointCongr (E.baseChange_baseChange (A := G) U))

omit [E.IsElliptic] [IsSepClosed U] in
private theorem baseChange_pointMap_equivariant (τ : U ≃ₐ[G] U)
    (x : ((E⁄G)⁄U).toAffine.Point) :
    pointCongr (E.baseChange_baseChange (A := G) U)
        (Affine.Point.map τ.toAlgHom x) =
      Affine.Point.map (τ.restrictScalars F).toAlgHom
        (pointCongr (E.baseChange_baseChange (A := G) U) x) := by
  rcases x with _ | ⟨x, y, h⟩
  · change pointCongr _ (Affine.Point.map τ.toAlgHom 0) =
      Affine.Point.map (τ.restrictScalars F).toAlgHom (pointCongr _ 0)
    simp only [map_zero]
  · simp only [Affine.Point.map_some, pointCongr_some]
    rfl

omit [IsSepClosed U] [E.IsElliptic] in
/-- Changing the field of definition to (G) makes the actual Tate module
action over (U) the restriction of the action over (F). -/
theorem tameTateModuleBaseChangeEquiv_equivariant (τ : U ≃ₐ[G] U)
    (x : TateModule q ((E⁄G)⁄U).toAffine.Point) :
    tameTateModuleBaseChangeEquiv (F := F) (G := G) (U := U) E q
        ((E⁄G).tateModuleGaloisRepresentation q τ x) =
      E.tateModuleGaloisRepresentation q (τ.restrictScalars F)
        (tameTateModuleBaseChangeEquiv (F := F) (G := G) (U := U) E q x) := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  simp only [tameTateModuleBaseChangeEquiv, TateModule.mapLinearEquiv_apply,
    TateModule.proj_map, TateModule.levelMap_apply,
    WeierstrassCurve.coe_proj_tateModuleGaloisRepresentation]
  exact baseChange_pointMap_equivariant E τ _

/-- The arithmetic matrices over (U) agree up to a single change of basis
for all (G)-automorphisms of (U). -/
theorem tamePadicAction_baseChange (hU : (q : U) ≠ 0) :
    ∃ c : GL (Fin 2) ℤ_[q], ∀ τ : U ≃ₐ[G] U,
      tamePadicAction E q hU (τ.restrictScalars F) =
        c * tamePadicAction (E⁄G) q hU τ * c⁻¹ := by
  obtain ⟨c, hc⟩ := toGL_equivariant (tamePadicBasis (E⁄G) q hU)
    (tamePadicBasis E q hU) (tameTateModuleBaseChangeEquiv E q)
  exact ⟨c, fun τ ↦ hc _ _ (tameTateModuleBaseChangeEquiv_equivariant E q τ)⟩

end BaseChange

section Comparison

variable {F G L U : Type} [Field F] [Field G] [Field L] [Field U]
    [IsSepClosed L] [IsSepClosed U] [Algebra F G] [Algebra F L] [Algebra F U]
    [Algebra G U] [Algebra L U] [IsScalarTower F G U] [IsScalarTower F L U]
variable (E : WeierstrassCurve F) [E.IsElliptic]

/-- Compare the two arithmetic actions when the (G)-automorphism on (U)
and the (F)-automorphism on (L) agree on the image of (L). -/
theorem tamePadicAction_baseChange_of_restriction (q : ℕ) [Fact q.Prime]
    (hq : (q : L) ≠ 0) (hU : (q : U) ≠ 0) :
    ∃ c : GL (Fin 2) ℤ_[q], ∀ (σ : L ≃ₐ[F] L) (τ : U ≃ₐ[G] U),
      (∀ a : L, τ (algebraMap L U a) = algebraMap L U (σ a)) →
      tamePadicAction (E⁄G) q hU τ = c * tamePadicAction E q hq σ * c⁻¹ := by
  obtain ⟨c, hc⟩ := tamePadicAction_of_restriction (U := U) E q hq hU
  obtain ⟨d, hd⟩ := tamePadicAction_baseChange (G := G) E q hU
  refine ⟨d⁻¹ * c, fun σ τ hστ ↦ ?_⟩
  have he := (hd τ).symm.trans (hc σ (τ.restrictScalars F) hστ)
  calc
    _ = d⁻¹ * (d * tamePadicAction (E⁄G) q hU τ * d⁻¹) * d := by group
    _ = _ := by rw [he]; group

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- A family of changes of basis compares the actual arithmetic action at
every tame prime, uniformly in the compatible pair of automorphisms. -/
theorem tamePadicAction_all_baseChange_of_restriction :
    ∃ c : ∀ q : {q : Nat.Primes // (q : ℕ) ≠ p}, GL (Fin 2) ℤ_[(q.val : ℕ)],
      ∀ (σ : L ≃ₐ[F] L) (τ : U ≃ₐ[G] U),
        (∀ a : L, τ (algebraMap L U a) = algebraMap L U (σ a)) →
        ∀ q : {q : Nat.Primes // (q : ℕ) ≠ p},
          tamePadicAction (E⁄G) q.val
              (cast_ne_zero_of_otherPrime (F := F) (L := U) q.val q.property) τ =
            c q * tamePadicAction E q.val
              (cast_ne_zero_of_otherPrime (F := F) (L := L) q.val q.property) σ * (c q)⁻¹ := by
  have h (q : {q : Nat.Primes // (q : ℕ) ≠ p}) :=
    tamePadicAction_baseChange_of_restriction E q.val
      (cast_ne_zero_of_otherPrime (F := F) (L := L) q.val q.property)
      (cast_ne_zero_of_otherPrime (F := F) (L := U) q.val q.property)
    (L := L) (G := G)
  choose c hc using h
  exact ⟨c, fun σ τ hστ q ↦ hc q σ τ hστ⟩

end Comparison

#print axioms tameTateModuleBaseChangeEquiv_equivariant
#print axioms tamePadicAction_baseChange
#print axioms tamePadicAction_all_baseChange_of_restriction

#print axioms tameTateModuleClosureEquiv_equivariant
#print axioms tamePadicAction_of_restriction

end
end IgusaArithmetic
