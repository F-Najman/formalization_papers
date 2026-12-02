import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import IgusaTowerGonality

/-!
# The oriented bases in Lemma 7.2

The basis count uses the alternating, left-separating Weil pairing on the actual
prime-to-characteristic torsion module of a Weierstrass curve.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve
open scoped MatrixGroups

namespace IgusaPrincipalMass

section Bases

variable {N : ℕ} {M V : Type*}
  [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup V] [Module (ZMod N) V]

/-- Every ordered basis is uniquely obtained from a reference basis by an invertible matrix. -/
noncomputable def basisMatrixEquiv (b : Module.Basis (Fin 2) (ZMod N) M) :
    GL (Fin 2) (ZMod N) ≃ Module.Basis (Fin 2) (ZMod N) M :=
  Equiv.ofBijective (fun g ↦ b.map (b.toGL.symm g)) ⟨by
    intro g g' h
    apply b.toGL.symm.injective
    apply LinearEquiv.toLinearMap_injective
    refine b.ext fun i ↦ ?_
    change b.toGL.symm g (b i) = b.toGL.symm g' (b i)
    exact congrArg (fun c : Module.Basis (Fin 2) (ZMod N) M ↦ c i) h, by
    intro c
    refine ⟨b.toGL (b.equiv c (Equiv.refl _)), ?_⟩
    ext i
    simp⟩

theorem pairing_basisMatrixEquiv (b : Module.Basis (Fin 2) (ZMod N) M)
    {ω : M →ₗ[ZMod N] M →ₗ[ZMod N] V} (hω : ω.IsAlt) (g : GL (Fin 2) (ZMod N)) :
    ω (basisMatrixEquiv b g 0) (basisMatrixEquiv b g 1) =
      (Matrix.GeneralLinearGroup.det g : ZMod N) • ω (b 0) (b 1) := by
  let f := b.toGL.symm g
  have hd : (Matrix.GeneralLinearGroup.det g : ZMod N) = LinearMap.det f.toLinearMap := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, ← LinearMap.det_toMatrix b, ← Module.Basis.coe_toGL,
      MulEquiv.apply_symm_apply]
  have h := hω.compl₁₂_self_eq_det_smul b f.toLinearMap
  change ω (f (b 0)) (f (b 1)) = (Matrix.GeneralLinearGroup.det g : ZMod N) • ω (b 0) (b 1)
  simpa only [LinearEquiv.coe_coe, LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_apply, hd] using
      congrArg (fun v : M →ₗ[ZMod N] M →ₗ[ZMod N] V ↦ v (b 0) (b 1)) h

private theorem basisValue_smul_injective (b : Module.Basis (Fin 2) (ZMod N) M)
    {ω : M →ₗ[ZMod N] M →ₗ[ZMod N] V} (hω : ω.IsAlt) (hs : ω.SeparatingLeft) :
    Function.Injective (fun c : ZMod N ↦ c • ω (b 0) (b 1)) := by
  intro c d h
  apply sub_eq_zero.mp
  apply hω.eq_zero_of_smul_apply_basis_eq_zero b hs
  rw [sub_smul, sub_eq_zero]
  exact h

end Bases

section Weil

variable {K : Type*} [Field K] [DecidableEq K] [IsSepClosed K]
variable (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) [NeZero N]
variable (hN : (N : K) ≠ 0)

/-- Ordered bases with a fixed value of the Weil pairing. -/
abbrev WeilBases (ζ : Additive (rootsOfUnity N K)) :=
  {b : Module.Basis (Fin 2) (ZMod N) (AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) //
    weilPairingBilin W N hN (b 0) (b 1) = ζ}

omit [DecidableEq K] [IsSepClosed K] in
private theorem primitive_smul_bijective (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Function.Bijective (fun c : ZMod N ↦ c • ζ) := by
  have h₁ : hζ.zmodEquivRootsOfUnity 1 = ζ := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simpa using hζ.coe_zmodEquivRootsOfUnity_apply_natCast 1
  convert hζ.zmodEquivRootsOfUnity.bijective using 1
  funext c
  calc
    c • ζ = c • hζ.zmodEquivRootsOfUnity 1 := congrArg (c • ·) h₁.symm
    _ = hζ.zmodEquivRootsOfUnity c := by
      rw [← ZMod.map_smul hζ.zmodEquivRootsOfUnity, smul_eq_mul, mul_one]

/-- A primitive value is attained on a basis of the actual torsion module. -/
theorem nonempty_weilBases (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) : Nonempty (WeilBases W N hN ζ) := by
  obtain ⟨b⟩ := W.nonempty_basis_torsionBy N hN
  let ω := weilPairingBilin W N hN
  have ha := isAlt_weilPairingBilin W N hN
  have hs := separatingLeft_weilPairingBilin W N hN
  obtain ⟨c, hc⟩ := (primitive_smul_bijective N ζ hζ).surjective (ω (b 0) (b 1))
  have hi := basisValue_smul_injective b ha hs
  let e := hζ.zmodEquivRootsOfUnity
  have hcard : Nat.card (Additive (rootsOfUnity N K)) ≤ Nat.card (ZMod N) :=
    (Nat.card_congr e.toEquiv).ge
  obtain ⟨d, hd⟩ := (hi.bijective_of_nat_card_le hcard).surjective ζ
  change c • ζ = ω (b 0) (b 1) at hc
  change d • ω (b 0) (b 1) = ζ at hd
  have hdc : d * c = 1 := (primitive_smul_bijective N ζ hζ).injective (by
    rw [mul_smul, hc, hd, one_smul])
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective
    (n := Fin 2) (R := ZMod N) (⟨d, c, hdc, mul_comm c d ▸ hdc⟩ : (ZMod N)ˣ)
  refine ⟨⟨basisMatrixEquiv b g, ?_⟩⟩
  rw [pairing_basisMatrixEquiv b ha, hg]
  exact hd

/-- After choosing one oriented basis, the actual fixed Weil-pairing bases are in bijection
with the special linear group over `ZMod N`. -/
noncomputable def specialLinearEquivWeilBases (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    SL(2, ZMod N) ≃ WeilBases W N hN ζ := by
  let b₀ := Classical.choice (nonempty_weilBases W N hN ζ hζ)
  let b := b₀.val
  refine (Matrix.SpecialLinearGroup.toGLKerEquiv.toEquiv).trans
    ((basisMatrixEquiv b).subtypeEquiv fun g ↦ ?_)
  change Matrix.GeneralLinearGroup.det g = 1 ↔
    weilPairingBilin W N hN (basisMatrixEquiv b g 0) (basisMatrixEquiv b g 1) = ζ
  rw [pairing_basisMatrixEquiv b (isAlt_weilPairingBilin W N hN), b₀.property]
  constructor
  · intro h
    rw [h, Units.val_one, one_smul]
  · intro h
    apply Units.ext
    exact (primitive_smul_bijective N ζ hζ).injective (h.trans (one_smul _ _).symm)

theorem card_weilBases (hlevel : 3 ≤ N) (ζ : Additive (rootsOfUnity N K))
    (hζ : IsPrimitiveRoot (ζ.toMul : Kˣ) N) :
    Nat.card (WeilBases W N hN ζ) = 2 * IgusaGonality.principalIndex N := by
  rw [← Nat.card_congr (specialLinearEquivWeilBases W N hN ζ hζ)]
  exact (IgusaGonality.two_mul_principalIndex_eq_card_SL hlevel).symm

#print axioms card_weilBases

end Weil

end IgusaPrincipalMass
