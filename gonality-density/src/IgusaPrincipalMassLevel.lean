import IgusaPrincipalMassPairing
import SupersingularGonality

/-!
# Full-level structures and the fixed Weil-pairing fibre

We transport the Weil pairing to Tau Ceti's actual `Γ(N)` structures at a
Weierstrass model over a separably closed field.
-/

open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Isogeny WeierstrassCurve NajmanSupersingular
open scoped MatrixGroups

namespace IgusaPrincipalMass

noncomputable section

universe u
variable {K : Type u} [Field K] [IsSepClosed K] [DecidableEq K]
variable (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) [NeZero N] (hN : (N : K) ≠ 0)

private abbrev Model := weierstrassEllObj W

private abbrev FullLevel := (ModuliProblem.gamma (Spec (.of K)) N).obj (op (Model W))

private abbrev Torsion := AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)

private abbrev Standard := Multiplicative (ZMod N × ZMod N)

private abbrev CurvePoints := (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk W.toEllipticCurveGeom.structureMap)

omit [IsSepClosed K] [DecidableEq K] [W.IsElliptic] [NeZero N] in
private theorem level_ne_zero_residueFields (hN : (N : K) ≠ 0) (s : Spec (.of K)) :
    (N : (Spec (.of K)).residueField s) ≠ 0 :=
  (Spec.natCast_residueField_ne_zero_iff s).mpr hN

private noncomputable def naiveEquiv :
    FullLevel W N ≃ {φ : Standard N →* CurvePoints W // W.toEllipticCurveGeom.IsFiberwiseInjective φ} :=
  ((ModuliProblem.gammaIsoGammaNaive (Spec (.of K)) N (level_ne_zero_residueFields N hN)).app
    (op (Model W))).toEquiv.trans (ModuliProblem.naiveLevelEquiv (Model W))

private abbrev TorsionKernel := (IsMonHom.monoidHom (W.toEllipticCurveGeom.mulBy N)
  (𝟙_ (Over (Spec (.of K))))).ker

private noncomputable def torsionKernelEquiv :
    TorsionKernel W N ≃* Multiplicative (Torsion W N) :=
  (W.toEllipticCurveGeom.torsionPointsMulEquiv N _).symm.trans
    (W.toEllipticCurveGeomTorsionPointsMulEquiv N)

private noncomputable def naiveHomEquivTorsionKernel :
    {φ : Standard N →* CurvePoints W // W.toEllipticCurveGeom.IsFiberwiseInjective φ} ≃
      (Standard N ≃* TorsionKernel W N) where
  toFun φ :=
    let ψ := φ.val.codRestrict _ (fun x ↦ EllipticCurveGeom.range_le_ker_mulBy φ.val ⟨x, rfl⟩)
    MulEquiv.ofBijective ψ ⟨by
      intro x y heq
      exact (W.toEllipticCurveGeom.isFiberwiseInjective_iff_injective _).mp φ.property
        (congrArg Subtype.val heq), by
      intro y
      have hy : y.val ∈ φ.val.range :=
        ((W.toEllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker hN _).mp φ.property).symm ▸
          y.property
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩⟩
  invFun ψ :=
    ⟨(Subgroup.subtype _).comp ψ.toMonoidHom,
      (W.toEllipticCurveGeom.isFiberwiseInjective_iff_injective _).mpr
        (Subtype.val_injective.comp ψ.injective)⟩
  left_inv φ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv ψ := by
    ext x
    rfl

private noncomputable def fullLevelEquivLinearEquiv :
    FullLevel W N ≃ ((ZMod N × ZMod N) ≃ₗ[ZMod N] Torsion W N) :=
  ((naiveEquiv W N hN).trans (naiveHomEquivTorsionKernel W N hN)).trans
    ((Equiv.ofBijective
      (fun e : Standard N ≃* TorsionKernel W N ↦ e.trans (torsionKernelEquiv W N))
      ⟨fun _ _ h ↦ MulEquiv.ext fun a ↦ (torsionKernelEquiv W N).injective
        (DFunLike.congr_fun h a),
        fun e ↦ ⟨e.trans (torsionKernelEquiv W N).symm, by ext a; simp⟩⟩).trans
      (AddEquiv.toMultiplicative.symm.trans
        { toFun := fun e ↦ { e with map_smul' := ZMod.map_smul e }
          invFun := LinearEquiv.toAddEquiv
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }))

/-- Prime-to-characteristic full-level structures are exactly the ordered bases of affine
`N`-torsion. -/
noncomputable def fullLevelEquivBasis :
    FullLevel W N ≃ Module.Basis (Fin 2) (ZMod N) (Torsion W N) :=
  (fullLevelEquivLinearEquiv W N hN).trans
    { toFun := fun e ↦ (Module.Basis.finTwoProd (ZMod N)).map e
      invFun := fun b ↦ (Module.Basis.finTwoProd (ZMod N)).equiv b (Equiv.refl _)
      left_inv := by
        intro e
        apply LinearEquiv.toLinearMap_injective
        refine (Module.Basis.finTwoProd (ZMod N)).ext fun i ↦ ?_
        change ((Module.Basis.finTwoProd (ZMod N)).equiv _ _)
          ((Module.Basis.finTwoProd (ZMod N)) i) = e ((Module.Basis.finTwoProd (ZMod N)) i)
        simp
      right_inv := by
        intro b
        ext i
        simp }

/-- Each basis vector is the field point obtained by evaluating the Drinfeld
homomorphism on the corresponding standard basis vector. -/
theorem fullLevelEquivBasis_apply (α : FullLevel W N) (i : Fin 2) :
    (fullLevelEquivBasis W N hN α i).val =
      (W.toEllipticCurveGeomPointsMulEquiv
        ((ModuliProblem.gammaEquiv (Model W) α).val
          (.ofAdd (Module.Basis.finTwoProd (ZMod N) i)))).toAdd := by
  change
    (W.toEllipticCurveGeomTorsionPointsMulEquiv N
      ((W.toEllipticCurveGeom.torsionPointsMulEquiv N _).symm
        ⟨(naiveEquiv W N hN α).val (.ofAdd (Module.Basis.finTwoProd (ZMod N) i)), _⟩)).toAdd.val = _
  rw [WeierstrassCurve.toAdd_toEllipticCurveGeomTorsionPointsMulEquiv]
  have h := (W.toEllipticCurveGeom.torsionPointsMulEquiv N _).apply_symm_apply
    ⟨(naiveEquiv W N hN α).val (.ofAdd (Module.Basis.finTwoProd (ZMod N) i)),
      EllipticCurveGeom.range_le_ker_mulBy (naiveEquiv W N hN α).val ⟨_, rfl⟩⟩
  have hv := congrArg Subtype.val h
  change _ ≫ (W.toEllipticCurveGeom.torsionι N) = _ at hv
  rw [hv]
  change (W.toEllipticCurveGeomPointsMulEquiv
    ((ModuliProblem.naiveLevelEquiv (Model W)
      ((ModuliProblem.gammaToGammaNaive (Spec (.of K)) N (level_ne_zero_residueFields N hN)).app
        (op (Model W)) α)).val _)).toAdd = _
  rw [ModuliProblem.naiveLevelEquiv_gammaToGammaNaive_app]

/-- The actual Weil pairing evaluated on the two vectors in a full-level structure. -/
noncomputable def fullLevelWeilPairing (α : FullLevel W N) : Additive (rootsOfUnity N K) :=
  let b := fullLevelEquivBasis W N hN α
  weilPairingBilin W N hN (b 0) (b 1)

/-- Full-level structures with one prescribed Weil-pairing value. -/
abbrev OrientedLevel (ζ : Additive (rootsOfUnity N K)) :=
  {α : FullLevel W N // fullLevelWeilPairing W N hN α = ζ}

theorem card_orientedLevel (hlevel : 3 ≤ N) (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Nat.card (OrientedLevel W N hN ζ) = 2 * IgusaGonality.principalIndex N := by
  let e : OrientedLevel W N hN ζ ≃ WeilBases W N hN ζ :=
    (fullLevelEquivBasis W N hN).subtypeEquiv (fun _ ↦ Iff.rfl)
  exact (Nat.card_congr e).trans (card_weilBases W N hN hlevel ζ hζ)

#print axioms card_orientedLevel

end

end IgusaPrincipalMass
