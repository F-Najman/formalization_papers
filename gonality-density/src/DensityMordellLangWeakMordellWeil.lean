import DensityMordellLangCommonDivisionField
import DensityMordellLangGaloisPointGroup
import DensityMordellLangFiniteIsogeny
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange

/-! # Weak Mordell–Weil from good reduction outside finitely many places -/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry
open IsDedekindDomain NumberField

namespace GonalityDensity

universe u

noncomputable section

variable {k : Type u} [Field k] [NumberField k]

local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of k)))

set_option backward.isDefEq.respectTransparency false in
omit [NumberField k] in
private theorem finite_abelian_extensionPoint_torsion {L : Type u} [Field L] [Algebra k L]
    (A : AbelianVariety k) (n : ℕ) (hn : IsUnit (n : L)) :
    Finite {x : Additive (Over.mk (Spec.algebraMap k L) ⟶ A.toOver) // n • x = 0} := by
  let UL := 𝟙_ (Over (Spec (CommRingCat.of L)))
  let a := Spec.algebraMap k L
  let e : (Over.map a).obj UL ≅ Over.mk a :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _) ≫ a = (𝟙 _) ≫ a
      rfl)
  let f : (Over.mk a ⟶ A.toOver) →* ((Over.map a).obj UL ⟶ A.toOver) :=
    { toFun := fun x ↦ e.hom ≫ x
      map_one' := MonObj.comp_one _
      map_mul' := MonObj.comp_mul e.hom }
  let j := (A.baseChangePointMulEquiv L UL).symm.toMonoidHom.comp f
  have hj : Function.Injective j := fun x y h ↦
    (cancel_epi e.hom).mp ((A.baseChangePointMulEquiv L UL).symm.injective h)
  have hFin := finite_abelian_section_torsion (A.baseChange L) n hn
  let g := j.toAdditive
  let gT (x : {x : Additive (Over.mk a ⟶ A.toOver) // n • x = 0}) :
      {x : Additive (UL ⟶ (A.baseChange L).toOver) // n • x = 0} :=
    ⟨g x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  exact Finite.of_injective gT (fun x y h ↦ Subtype.ext (hj (congrArg (fun z ↦ z.val.toMul) h)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- For an abelian variety with good reduction away from finitely many primes, the rational
point group modulo multiplication by a nonzero integer is finite. -/
theorem finite_rational_quotient_of_abelian_goodReduction
    (A : AbelianVariety k) (n : ℕ) (hn : n ≠ 0)
    (S : Set (HeightOneSpectrum (𝓞 k))) (hS : S.Finite)
    (hModel : ∀ v ∉ S, Nonempty (AbelianDvrGroupModel A v)) :
    Finite (Additive (U ⟶ A.toOver) ⧸ multiplicationRange (Additive (U ⟶ A.toOver)) n) := by
  obtain ⟨L, hFin, hGal, hDiv⟩ :=
    exists_uniform_abelian_division_field_of_goodReduction (Ω := AlgebraicClosure k) A n hn S hS hModel
  let ρ := pointGroupGaloisRepresentation (L := L) A
  let e := rationalPointGroupEquivInvariants (L := L) A
  have hT := finite_abelian_extensionPoint_torsion (L := L) A n
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
  have hQuot : Finite (ρ.invariants ⧸ multiplicationRange (↥ρ.invariants) n) := by
    apply finite_invariant_weakQuotient_of_uniform_divisions ρ n
    intro x
    obtain ⟨p, hp⟩ := e.surjective x
    obtain ⟨q, hq⟩ := hDiv p.toMul
    refine ⟨Additive.ofMul q, ?_⟩
    apply congrArg Additive.ofMul
    change q ^ n = x.val.toMul
    rw [← hp]
    exact hq.trans (rationalPointGroupEquivInvariants_apply_val A p).symm
  let P := multiplicationRange (Additive (U ⟶ A.toOver)) n
  let Q := multiplicationRange (↥ρ.invariants) n
  have he : P.map e.toLinearMap = Q := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨e y, (map_nsmul e n y).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      exact ⟨n • z, ⟨z, rfl⟩, map_nsmul e n z⟩
  exact Finite.of_equiv _ (Submodule.Quotient.equiv P Q e he).symm.toEquiv

#print axioms finite_rational_quotient_of_abelian_goodReduction

end
end GonalityDensity
