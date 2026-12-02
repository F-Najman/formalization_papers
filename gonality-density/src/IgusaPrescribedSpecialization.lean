import IgusaPrincipalMassLevel
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.BaseChange

/-! # The translation quotient under reduction

The field-level Weil pairing is the ratio of a translated principal function
to the original function. This reduction applies when a common unit
represents the prescribed divisor on both fibres and the reduction map
intertwines translation. -/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace IgusaPrescribedPairing

noncomputable section

attribute [local instance] Classical.decEq

private theorem map_unitQuotient {A F : Type*} [CommRing A] [Field F]
    (f : A →+* F) (σ : A ≃+* A) (g : Aˣ) :
    f (((Units.map σ.toRingHom.toMonoidHom) g * g⁻¹ : Aˣ) : A) =
      f (σ (g : A)) / f (g : A) := by
  rw [Units.val_mul, map_mul, Units.coe_map]
  change f (σ (g : A)) * (((Units.map f.toMonoidHom) g⁻¹ : Fˣ) : F) = _
  rw [map_inv, Units.val_inv_eq_inv_val, Units.coe_map, div_eq_mul_inv]
  rfl

variable {F L R A : Type*} [Field F] [Field L] [IsSepClosed F] [IsSepClosed L]
  [CommRing R] [CommRing A]

variable (W : WeierstrassCurve F) (V : WeierstrassCurve L) [W.IsElliptic] [V.IsElliptic]
variable {N : ℕ} [NeZero N] (hf : (N : F) ≠ 0) (hl : (N : L) ≠ 0)

private abbrev WD := W.toAffine.FunctionField
private abbrev VD := V.toAffine.FunctionField

private abbrev genericTranslation (S : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ)) :=
  translation W.toAffine (Point.equivBaseChangeSelf W.toAffine S)

private abbrev specialTranslation (S : AddSubgroup.torsionBy V.toAffine.Point (N : ℤ)) :=
  translation V.toAffine (Point.equivBaseChangeSelf V.toAffine S)

/-- Given an integral principal function for the Weil divisor on both fibres,
the field-level Weil pairing preserves its prescribed root under reduction.
Here `A` is the ring in which the generic principal function and its
translate are units, and `red` maps it to the function field of the special
fibre. The required divisor comparison is expressed by `hG` and `hS`. -/
theorem weilPairing_specializes_of_principalUnit
    (Pg Qg : AddSubgroup.torsionBy W.toAffine.Point (N : ℤ))
    (Ps Qs : AddSubgroup.torsionBy V.toAffine.Point (N : ℤ))
    (j : R →+* F) (s : R →+* L) (r : R →+* A)
    (emb : A →+* WD W) (red : A →+* VD V)
    (hemb : Function.Injective emb)
    (hbaseG : emb.comp r = (algebraMap F (WD W)).comp j)
    (hbaseS : red.comp r = (algebraMap L (VD V)).comp s)
    (σ : A ≃+* A) (g : Aˣ)
    (htransG : emb (σ (g : A)) =
      genericTranslation W Pg (emb (g : A)))
    (htransS : red (σ (g : A)) =
      specialTranslation V Ps (red (g : A)))
    (hψg : psiFunctionField W (N : ℤ) ≠ 0)
    (hψs : psiFunctionField V (N : ℤ) ≠ 0)
    (hG : Divisor.principal W.toAffine.isFunctionField (Units.map emb.toMonoidHom g) =
      weilPairingDivisor W hψg Qg)
    (hS : Divisor.principal V.toAffine.isFunctionField (Units.map red.toMonoidHom g) =
      weilPairingDivisor V hψs Qs)
    (ζ : rootsOfUnity N R)
    (hζ : weilPairing W N hf Pg Qg = Additive.ofMul (restrictRootsOfUnity j N ζ)) :
    weilPairing V N hl Ps Qs = Additive.ofMul (restrictRootsOfUnity s N ζ) := by
  let q : Aˣ := (Units.map σ.toRingHom.toMonoidHom) g * g⁻¹
  have H := algebraMap_weilPairing W N hf (S := Pg) hG
  have H' := algebraMap_weilPairing V N hl (S := Ps) hS
  have hqG : emb (q : A) = algebraMap F (WD W) (j ((ζ : Rˣ) : R)) := by
    rw [map_unitQuotient, htransG]
    rw [hζ, toMul_ofMul, restrictRootsOfUnity_coe_apply] at H
    exact H.symm
  have hqR : (q : A) = r ((ζ : Rˣ) : R) :=
    hemb (hqG.trans (DFunLike.congr_fun hbaseG ((ζ : Rˣ) : R)).symm)
  have hqS : red (q : A) = algebraMap L (VD V) (s ((ζ : Rˣ) : R)) :=
    (congrArg red hqR).trans (DFunLike.congr_fun hbaseS ((ζ : Rˣ) : R))
  rw [map_unitQuotient, htransS] at hqS
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap L (VD V)).injective
  rw [toMul_ofMul, restrictRootsOfUnity_coe_apply]
  exact H'.trans hqS

omit [CommRing A] [Field F] [IsSepClosed F] [Field L] [IsSepClosed L] [CommRing R] in
/-- At a discrete valuation ring of a curve function field, a principal function
can be represented by a unit with the same divisor if the uniformizer comes
from a nonzero constant. -/
theorem exists_dvrUnit_with_same_principalDivisor
    {B k K : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field k] [Field K] [Algebra k K] [Algebra B K] [IsFractionRing B K]
    (hK : IsFunctionField k K) {π : B} (hπ : Irreducible π)
    {c : k} (hc : algebraMap B K π = algebraMap k K c) (f : Kˣ) :
    ∃ (u : Bˣ) (m : ℤ),
      (f : K) = algebraMap B K (u : B) * (algebraMap B K π) ^ m ∧
      Divisor.principal hK (Units.map (algebraMap B K).toMonoidHom u) =
        Divisor.principal hK f := by
  obtain ⟨m, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ f.ne_zero
  have he : (f : K) = algebraMap B K (u : B) * (algebraMap B K π) ^ m := by
    simpa only [Units.smul_def, Algebra.smul_def] using hu
  have hc0 : c ≠ 0 := by
    intro h
    apply hπ.ne_zero
    apply (IsFractionRing.injective B K)
    simp [hc, h]
  let a := (Units.mk0 c hc0) ^ m
  let t := Units.map (algebraMap k K).toMonoidHom a
  have ht : (t : K) = (algebraMap B K π) ^ m := by
    change algebraMap k K (((Units.mk0 c hc0) ^ m : kˣ) : k) = _
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, hc]
  have hdiv : Divisor.principal hK t = 0 := by
    apply Divisor.principal_eq_zero_of_isAlgebraic hK
    change IsAlgebraic k (algebraMap k K (a : k))
    exact isAlgebraic_algebraMap (a : k)
  have hfu : f = Units.map (algebraMap B K).toMonoidHom u * t :=
    Units.ext (he.trans (congrArg (fun x : K => algebraMap B K (u : B) * x) ht).symm)
  refine ⟨u, m, he, ?_⟩
  rw [hfu, Divisor.principal_mul, hdiv, add_zero]

#print axioms weilPairing_specializes_of_principalUnit
#print axioms exists_dvrUnit_with_same_principalDivisor

end
end IgusaPrescribedPairing
