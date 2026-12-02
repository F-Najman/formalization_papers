import IgusaArithmeticTameReduction
import TauCeti.Data.ZMod.Divisibility

/-! # The compatible basis of composite-order elliptic torsion -/

open TauCeti WeierstrassCurve
open scoped Classical DirectSum MatrixGroups WeierstrassCurve

namespace IgusaArithmetic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {F L : Type} [Field F] [Field L] [IsSepClosed L] [Algebra F L]
variable (E : WeierstrassCurve F) [E.IsElliptic]
variable {p : ℕ} [Fact p.Prime] [CharP F p]
variable (M : IgusaAdelic.Level p)

private abbrev G (N : ℕ) := AddSubgroup.torsionBy (E⁄L).toAffine.Point (N : ℤ)
private abbrev m (q : M.N.primeFactors) := q.val ^ M.N.factorization q
private abbrev R (q : M.N.primeFactors) := ZMod (m M q)
private abbrev d (q : M.N.primeFactors) := IgusaAdelic.factorPower_dvd M.pos.ne' q
private abbrev S (q : M.N.primeFactors) := Submodule.torsionBy ℤ (G (L := L) E M.N) (m M q : ℤ)

private instance levelNeZero : NeZero M.N := ⟨M.pos.ne'⟩
private instance primeFact (q : M.N.primeFactors) : Fact q.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors q.property⟩

private abbrev loc (q : M.N.primeFactors) :
    Module.Basis (Fin 2) (R M q) (G (L := L) E (m M q)) :=
  let i := IgusaAdelic.factorPrime M.tame q
  tameReductionBasis (L := L) E q.val
    (cast_ne_zero_of_otherPrime (F := F) (L := L) (p := p) ⟨i.val, i.property.1⟩ i.property.2)
    (M.N.factorization q)

private def nestedEquiv (q : M.N.primeFactors) :
    S (L := L) E M q ≃+ G (L := L) E (m M q) :=
  TauCeti.AddSubgroup.torsionByTorsionByEquiv (by exact_mod_cast d M q)

@[instance_reducible] private def primaryDecomposition : DirectSum.Decomposition (S (L := L) E M) :=
  (TauCeti.Submodule.torsionBy_primeFactors_isInternal M.pos.ne'
    (Submodule.torsionBy_isTorsionBy (M.N : ℤ))).chooseDecomposition

private def primaryCoordinates :
    G (L := L) E M.N ≃+ ((q : M.N.primeFactors) → G (L := L) E (m M q)) :=
  letI := primaryDecomposition (L := L) E M
  (DirectSum.decomposeAddEquiv (S (L := L) E M)).trans
    ((DFinsupp.mapRange.addEquiv (nestedEquiv E M)).trans (DirectSum.addEquivProd _))

private def primaryIncl (q : M.N.primeFactors) : G (L := L) E (m M q) →+ G (L := L) E M.N :=
  (S (L := L) E M q).subtype.toAddMonoidHom.comp
    (nestedEquiv E M q).symm.toAddMonoidHom

omit [IsSepClosed L] [E.IsElliptic] [Fact p.Prime] [CharP F p] in
private theorem primaryIncl_coe (q : M.N.primeFactors) (x : G (L := L) E (m M q)) :
    (primaryIncl E M q x : (E⁄L).toAffine.Point) = x :=
  TauCeti.AddSubgroup.torsionByTorsionByEquiv_symm_apply_coe (by exact_mod_cast d M q) x

omit [IsSepClosed L] [E.IsElliptic] [Fact p.Prime] [CharP F p] in
private theorem primaryCoordinates_symm_apply (x : ∀ q, G (L := L) E (m M q)) :
    (primaryCoordinates E M).symm x = ∑ q, primaryIncl E M q (x q) := by
  let := primaryDecomposition (L := L) E M
  let v : ⨁ q, S (L := L) E M q :=
    (DFinsupp.mapRange.addEquiv (nestedEquiv E M)).symm ((DirectSum.addEquivProd _).symm x)
  change (DirectSum.decompose (S (L := L) E M)).symm v = _
  rw [← DirectSum.sum_univ_of v, DirectSum.decompose_symm_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [DirectSum.decompose_symm_of]
  rfl

private def crtCoordinates : ((q : M.N.primeFactors) → Fin 2 → R M q) ≃+ (Fin 2 → ZMod M.N) :=
  { toEquiv := (Equiv.piComm fun (q : M.N.primeFactors) (_ : Fin 2) ↦ R M q).trans
      (Equiv.piCongrRight fun _ ↦ (ZMod.equivPi M.N M.pos.ne').symm.toEquiv)
    map_add' := by
      intro x y
      funext i
      exact map_add (ZMod.equivPi M.N M.pos.ne').symm (fun q ↦ x q i) (fun q ↦ y q i) }

omit [Fact p.Prime] in
private theorem crtCoordinates_apply_cast
    (x : (q : M.N.primeFactors) → Fin 2 → R M q) (i : Fin 2) (q : M.N.primeFactors) :
    ZMod.castHom (d M q) (R M q) (crtCoordinates M x i) = x q i := by
  rw [← ZMod.equivPi_apply M.N M.pos.ne']
  exact congrFun ((ZMod.equivPi M.N M.pos.ne').apply_symm_apply (fun q ↦ x q i)) q

private def compositeCoordinatesAdd :
    G (L := L) E M.N ≃+ (Fin 2 → ZMod M.N) :=
  (primaryCoordinates E M).trans
    ((AddEquiv.piCongrRight (fun q ↦ (loc (L := L) E M q).equivFun.toAddEquiv)).trans
      (crtCoordinates M))

private def compositeCoordinates :
    G (L := L) E M.N ≃ₗ[ZMod M.N] (Fin 2 → ZMod M.N) :=
  let f := compositeCoordinatesAdd (L := L) E M
  LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap _) f.bijective

/-- The basis of the actual composite-order torsion obtained by assembling
the reductions of the chosen prime-adic Tate bases. -/
def tameCompositeBasis : Module.Basis (Fin 2) (ZMod M.N) (G (L := L) E M.N) :=
  (Pi.basisFun _ _).map (compositeCoordinates (L := L) E M).symm

private theorem tameCompositeBasis_repr
    (x : G (L := L) E M.N) (i : Fin 2) (q : M.N.primeFactors) :
    ZMod.castHom (d M q) (R M q) ((tameCompositeBasis E M).repr x i) =
      (loc E M q).repr (primaryCoordinates E M x q) i := by
  change ZMod.castHom (d M q) (R M q)
    ((Pi.basisFun (ZMod M.N) (Fin 2)).repr (compositeCoordinates E M x) i) = _
  rw [Pi.basisFun_repr]
  exact crtCoordinates_apply_cast M _ i q

private theorem primaryIncl_galois (q : M.N.primeFactors)
    (x : G (L := L) E (m M q)) (σ : L ≃ₐ[F] L) :
    tameLinearAction E M.N σ (primaryIncl E M q x) =
      primaryIncl E M q (tameLinearAction E (m M q) σ x) := by
  apply Subtype.ext
  rw [primaryIncl_coe, tameLinearAction_apply, E.torsionGaloisAction_apply_coe,
    primaryIncl_coe, tameLinearAction_apply, E.torsionGaloisAction_apply_coe]

private theorem primaryCoordinates_galois (x : G (L := L) E M.N) (σ : L ≃ₐ[F] L) :
    primaryCoordinates E M (tameLinearAction E M.N σ x) =
      fun q ↦ tameLinearAction E (m M q) σ (primaryCoordinates E M x q) := by
  apply (primaryCoordinates E M).symm.injective
  rw [AddEquiv.symm_apply_apply, primaryCoordinates_symm_apply]
  have hx : (∑ q, primaryIncl E M q (primaryCoordinates E M x q)) = x := by
    rw [← primaryCoordinates_symm_apply, AddEquiv.symm_apply_apply]
  conv_lhs => arg 2; rw [← hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ primaryIncl_galois E M q _ σ

private theorem primaryCoordinates_basis (j : Fin 2) (q : M.N.primeFactors) :
    primaryCoordinates (L := L) E M (tameCompositeBasis E M j) q = loc E M q j := by
  apply (loc E M q).repr.injective
  ext i
  rw [← tameCompositeBasis_repr, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  split_ifs
  · exact map_one (ZMod.castHom (d M q) (R M q))
  · exact map_zero (ZMod.castHom (d M q) (R M q))

variable {k : Type} [Field k] [IsAlgClosed k]
    [Algebra k F] [Algebra k L] [IsScalarTower k F L]

private theorem geometricTameAction_entry {N : ℕ} [NeZero N]
    (B : Module.Basis (Fin 2) (ZMod N) (G (L := L) E N)) (hN : (N : L) ≠ 0)
    (σ : L ≃ₐ[F] L) (i j : Fin 2) :
    (geometricTameAction (k := k) E N B hN σ).val i j =
      B.repr (tameLinearAction E N σ (B j)) i := by
  change (Matrix.SpecialLinearGroup.toGL
    (geometricTameAction (k := k) E N B hN σ)).val i j = _
  rw [geometricTameAction, toGL_tameSLAction]
  change ((B.toGL (tameLinearAction E N σ)).val) i j = _
  rw [Module.Basis.coe_toGL, LinearMap.toMatrix_apply]
  rfl

/-- The full mod-N reduction of the adelic Tate matrices is the geometric
Galois action on the actual N-torsion in the compatible composite basis. -/
theorem geometricAdelicAction_reduction_tame
    (hE : Transcendental k E.j) (hN : (M.N : L) ≠ 0) (σ : L ≃ₐ[F] L) :
    (IgusaAdelic.reduction M (geometricAdelicAction E (p := p) hE σ)).2 =
      geometricTameAction (k := k) E M.N (tameCompositeBasis E M) hN σ := by
  apply IgusaAdelic.sl_crt_ext M.pos.ne'
  intro q
  let z := IgusaAdelic.factorPrime M.tame q
  let hq : (q.val : L) ≠ 0 :=
    cast_ne_zero_of_otherPrime (F := F) (L := L) (p := p) ⟨z.val, z.property.1⟩ z.property.2
  have hqm : (m M q : L) ≠ 0 := by
    simpa only [m, Nat.cast_pow] using pow_ne_zero (M.N.factorization q) hq
  let : NeZero (m M q) := ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero⟩
  have hlocal :
      Matrix.SpecialLinearGroup.map (ZMod.castHom (d M q) (R M q))
        (IgusaAdelic.reduction M (geometricAdelicAction E (p := p) hE σ)).2 =
      geometricTameAction (k := k) E (m M q) (loc E M q) hqm σ :=
    geometricAdelicAction_reduction_prime E hE M q σ
  rw [hlocal]
  apply Subtype.ext
  ext i j
  change (geometricTameAction (k := k) E (m M q) (loc E M q) hqm σ).val i j =
    ZMod.castHom (d M q) (R M q)
      ((geometricTameAction (k := k) E M.N (tameCompositeBasis E M) hN σ).val i j)
  rw [geometricTameAction_entry, geometricTameAction_entry, tameCompositeBasis_repr,
    primaryCoordinates_galois]
  dsimp only
  rw [primaryCoordinates_basis]

#print axioms tameCompositeBasis
#print axioms tameCompositeBasis_repr
#print axioms geometricAdelicAction_reduction_tame

end
end IgusaArithmetic
