import IgusaSupersingularKernel
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Rank
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Residual
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section

/-! # The primitive divisor of the Verschiebung kernel

In level `p^(n+1)` both the full kernel and the kernel of the shorter
Verschiebung are divisors on the same Frobenius twist. Their difference gives
a finite flat extension of the ordinary generator locus across supersingular fibres.
-/

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry MonoidalCategory MonObj
open IgusaOrdinaryScheme

universe u

namespace IgusaPrimitiveDivisor
noncomputable section

variable {S : Scheme.{u}} {A B : EllipticCurveGeom S}

private abbrev inclusion (f : A.toCommGrp ⟶ B.toCommGrp) :=
  (kernel.ι f.hom).hom.hom.left

private theorem closed_inclusion (f : A.toCommGrp ⟶ B.toCommGrp) : IsClosedImmersion (inclusion f) :=
  MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left f.hom).flip B.isClosedImmersion_zero

private theorem kernelDivisor_cartier (f : A.toCommGrp ⟶ B.toCommGrp) {d : ℕ}
    (hf : GroupScheme.IsogenyOfDegree f.hom d) :
    (inclusion f).ker.IsRelativeEffectiveCartier A.structureMap := by
  have : Flat f.hom.hom.hom.left := hf.isIsogeny.flat
  have hz := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
    (f := B.structureMap) B.zero (by simp)
  have hp : IsPullback (inclusion f) (kernel f.hom).X.hom f.hom.hom.hom.left B.zero :=
    GroupScheme.isPullback_kernel_left f.hom
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback B.zero hp]
  have hw : f.hom.hom.hom.left ≫ B.structureMap = A.structureMap := Over.w _
  rw [← hw]
  exact hz.comap_of_flat f.hom.hom.hom.left

private theorem kernelDivisor_rank (f : A.toCommGrp ⟶ B.toCommGrp) {d : ℕ}
    (hf : GroupScheme.IsogenyOfDegree f.hom d) (s : S) :
    ((inclusion f).ker.subschemeι ≫ A.structureMap).finrank s = d := by
  have : IsFinite f.hom.hom.hom.left := hf.isIsogeny.isFinite
  have : Flat f.hom.hom.hom.left := hf.isIsogeny.flat
  have := closed_inclusion f
  have heq : (inclusion f).ker.subschemeι ≫ A.structureMap =
      inv (inclusion f).toImage ≫ (kernel f.hom).X.hom := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact Over.w _
  rw [heq, Scheme.Hom.finrank_comp_left_of_isIso]
  exact hf.degree_eq s

variable (E : EllipticCurveGeom S) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- Ideal of the full kernel at level `p^(n+1)`. -/
abbrev fullIdeal (n : ℕ) := (inclusion (iterate E p hS (n+1))).ker

/-- Ideal of the rank-`p^n` subgroup on the same twist. -/
abbrev smallerIdeal (n : ℕ) := (inclusion (tail E p hS n)).ker

theorem fullIdeal_le_smallerIdeal (n : ℕ) : fullIdeal E p hS n ≤ smallerIdeal E p hS n := by
  have h : smallerInclusion E p hS n ≫ kernel.ι (iterate E p hS (n+1)).hom =
      kernel.ι (tail E p hS n).hom := by simp [smallerInclusion]
  have h' : (smallerInclusion E p hS n).hom.hom.left ≫ inclusion (iterate E p hS (n+1)) = inclusion (tail E p hS n) := congrArg (fun t ↦ t.hom.hom.left) h
  unfold smallerIdeal
  rw [← h']
  exact Scheme.Hom.le_ker_comp _ _

/-- The residual scheme structure of the primitive divisor. -/
def primitiveIdeal (n : ℕ) :=
  (fullIdeal E p hS n).colon (smallerIdeal E p hS n)

theorem primitive_cartier (n : ℕ) :
    (primitiveIdeal E p hS n).IsRelativeEffectiveCartier (twist E p hS (n+1)).structureMap := by
  have hF := kernelDivisor_cartier _ (iterate_isogenyOfDegree E p hS (n+1))
  have hT := kernelDivisor_cartier _ (tail_isogenyOfDegree E p hS n)
  have := hT.flat
  exact hF.colon hT.isEffectiveCartier.locallyPrincipal (fullIdeal_le_smallerIdeal E p hS n)

abbrev structureMap (n : ℕ) :=
  (primitiveIdeal E p hS n).subschemeι ≫ (twist E p hS (n+1)).structureMap

theorem finite_flat (n : ℕ) : IsFinite (structureMap E p hS n) ∧ Flat (structureMap E p hS n) := by
  have h := primitive_cartier E p hS n
  exact ⟨h.isFinite, h.flat⟩

theorem finrank (n : ℕ) (s : S) :
    (structureMap E p hS n).finrank s = (p ^ (n + 1)).totient := by
  have hF := kernelDivisor_cartier _ (iterate_isogenyOfDegree E p hS (n+1))
  have hT := kernelDivisor_cartier _ (tail_isogenyOfDegree E p hS n)
  have := hF.flat
  have := hF.isFinite
  have h := congrFun (hT.finrank_colon_add_finrank (fullIdeal_le_smallerIdeal E p hS n)) s
  change (structureMap E p hS n).finrank s + _ = _ at h
  rw [kernelDivisor_rank _ (iterate_isogenyOfDegree E p hS (n+1)),
    kernelDivisor_rank _ (tail_isogenyOfDegree E p hS n)] at h
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime), Nat.mul_sub, Nat.mul_one]
  rw [pow_succ] at h
  omega

/-- The factorization by the shorter kernel as relative divisors. -/
theorem fullIdeal_eq_product (n : ℕ) :
    fullIdeal E p hS n = primitiveIdeal E p hS n * smallerIdeal E p hS n :=
  (fullIdeal E p hS n).eq_colon_mul _ (kernelDivisor_cartier _
    (tail_isogenyOfDegree E p hS n)).isEffectiveCartier.locallyPrincipal
    (fullIdeal_le_smallerIdeal E p hS n)

/-- Closed embedding of the residual divisor into the actual full kernel. -/
def toKernel (n : ℕ) :
    (primitiveIdeal E p hS n).subscheme ⟶ (levelKernel E p hS (n + 1)).X.left :=
  have := closed_inclusion (iterate E p hS (n+1))
  Scheme.IdealSheafData.inclusion ((fullIdeal E p hS n).le_colon (smallerIdeal E p hS n)) ≫
    inv (inclusion (iterate E p hS (n+1))).toImage

@[reassoc] theorem toKernel_comp_inclusion (n : ℕ) :
    toKernel E p hS n ≫ (kernel.ι (iterate E p hS (n+1)).hom).hom.hom.left =
      (primitiveIdeal E p hS n).subschemeι := by
  have := closed_inclusion (iterate E p hS (n+1))
  change (_ ≫ inv (inclusion (iterate E p hS (n+1))).toImage) ≫ inclusion _ = _
  have heq : inv (inclusion (iterate E p hS (n+1))).toImage ≫ inclusion _ =
      (fullIdeal E p hS n).subschemeι := (IsIso.inv_comp_eq _).mpr (Scheme.Hom.toImage_imageι _).symm
  rw [Category.assoc, heq]
  exact Scheme.IdealSheafData.inclusion_subschemeι _

instance (n : ℕ) : IsClosedImmersion (toKernel E p hS n) := by
  let i := inclusion (iterate E p hS (n+1))
  have : IsClosedImmersion i := closed_inclusion _
  have : IsClosedImmersion (toKernel E p hS n ≫ i) := by
    rw [show toKernel E p hS n ≫ i = _ from toKernel_comp_inclusion E p hS n]
    infer_instance
  exact IsClosedImmersion.of_comp (toKernel E p hS n) i

theorem surjective (n : ℕ) : Surjective (structureMap E p hS n) := by
  obtain ⟨hf, hflat⟩ := finite_flat E p hS n
  apply (Scheme.Hom.one_le_finrank_iff_surjective _).mp
  intro s
  change 1 ≤ (structureMap E p hS n).finrank s
  rw [finrank]
  exact Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)

/-- The residual divisor at every positive level on a supersingular elliptic
curve over an algebraically closed field has precisely one point. -/
theorem supersingular_unique {K : Type u} [Field K] [IsAlgClosed K]
    (C : EllipticCurveGeom (Spec (.of K))) (hK : (p : Γ(Spec (.of K), ⊤)) = 0)
    (hs : C.IsSupersingular p) (n : ℕ) :
    ∃! _ : (primitiveIdeal C p hK n).subscheme, True := by
  have := surjective C p hK n
  obtain ⟨x, _⟩ := (structureMap C p hK n).surjective (IsLocalRing.closedPoint K)
  have : Nonempty (primitiveIdeal C p hK n).subscheme := ⟨x⟩
  exact IgusaSupersingularKernel.existsUnique_point_of_closedSubscheme C p hK hs (n+1)
    (toKernel C p hK n)

private abbrev ordinaryInclusion (n : ℕ) :=
  (generatorOpen E p hS n).ι ≫ inclusion (iterate E p hS (n+1))

private theorem primitive_le_ordinary_ker (n : ℕ) :
    primitiveIdeal E p hS n ≤ (ordinaryInclusion E p hS n).ker := by
  let full := inclusion (iterate E p hS (n+1))
  let small := inclusion (tail E p hS n)
  let inc := (smallerInclusion E p hS n).hom.hom.left
  let g := ordinaryInclusion E p hS n
  have : IsClosedImmersion full := closed_inclusion _
  have : IsClosedImmersion small := closed_inclusion _
  have hcomp : inc ≫ full = small := by
    have h : smallerInclusion E p hS n ≫ kernel.ι (iterate E p hS (n+1)).hom =
        kernel.ι (tail E p hS n).hom := by simp [smallerInclusion]
    exact congrArg (fun t ↦ t.hom.hom.left) h
  have ht : (smallerIdeal E p hS n).comap g = ⊤ := by
    apply (Scheme.IdealSheafData.comap_eq_top_iff _ _).mpr
    apply top_le_iff.mp
    intro x _
    change g x ∉ (small.ker.support : Set _)
    rw [Scheme.Hom.support_ker, small.isClosedMap.isClosed_range.closure_eq]
    rintro ⟨y, hy⟩
    rw [← hcomp, Scheme.Hom.comp_apply] at hy
    exact x.property ⟨y, full.injective hy⟩
  have hfull : (fullIdeal E p hS n).comap g = ⊥ := by
    apply le_bot_iff.mp
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
    rw [Scheme.IdealSheafData.map_bot]
    exact Scheme.Hom.le_ker_comp _ _
  rw [fullIdeal_eq_product, Scheme.IdealSheafData.comap_mul, ht] at hfull
  rw [← Scheme.IdealSheafData.map_bot]
  apply Scheme.IdealSheafData.le_map_iff_comap_le.mpr
  simpa only [← Scheme.IdealSheafData.one_eq_top, _root_.mul_one] using hfull.le

/-- The ordinary generator open maps to the residual divisor over any base. -/
def fromGeneratorOpen (n : ℕ) :
    generators E p hS n ⟶ (primitiveIdeal E p hS n).subscheme :=
  IsClosedImmersion.lift (primitiveIdeal E p hS n).subschemeι (ordinaryInclusion E p hS n)
    (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact primitive_le_ordinary_ker E p hS n)

@[reassoc] theorem fromGeneratorOpen_ι (n : ℕ) :
    fromGeneratorOpen E p hS n ≫ (primitiveIdeal E p hS n).subschemeι =
      ordinaryInclusion E p hS n := IsClosedImmersion.lift_fac _ _ _

@[reassoc] theorem fromGeneratorOpen_structureMap (n : ℕ) :
    fromGeneratorOpen E p hS n ≫ structureMap E p hS n = generatorStructureMap E p hS n := by
  rw [structureMap, ← Category.assoc, fromGeneratorOpen_ι]
  change ((generatorOpen E p hS n).ι ≫ _) ≫ _ = _
  rw [Category.assoc]
  exact congrArg ((generatorOpen E p hS n).ι ≫ ·) (Over.w (kernel.ι (iterate E p hS (n+1)).hom).hom.hom)

/-- On the ordinary base the two schemes of primitive generators agree. -/
theorem isIso_fromGeneratorOpen (hOrd : IsGeometricallyOrdinary E p) (n : ℕ) :
    IsIso (fromGeneratorOpen E p hS n) := by
  obtain ⟨hfin, heta, hrank⟩ := generatorStructureMap_of_isGeometricallyOrdinary E p hS hOrd n
  let j := (generatorOpen E p hS n).ι
  have : IsFinite j := IsFinite.of_comp j (levelKernel E p hS (n+1)).X.hom
  have : IsClosedImmersion j := IsClosedImmersion.of_isPreimmersion j j.isClosedMap.isClosed_range
  have hclosed : IsClosedImmersion (inclusion (iterate E p hS (n+1))) := closed_inclusion _
  have : IsClosedImmersion (ordinaryInclusion E p hS n) :=
    inferInstanceAs (IsClosedImmersion (j ≫ inclusion (iterate E p hS (n+1))))
  have : IsClosedImmersion (fromGeneratorOpen E p hS n ≫ (primitiveIdeal E p hS n).subschemeι) := by
    rw [fromGeneratorOpen_ι]; infer_instance
  have := IsClosedImmersion.of_comp (fromGeneratorOpen E p hS n) (primitiveIdeal E p hS n).subschemeι
  obtain ⟨_, _⟩ := finite_flat E p hS n
  have : Flat (fromGeneratorOpen E p hS n ≫ structureMap E p hS n) := by
    rw [fromGeneratorOpen_structureMap]; infer_instance
  apply ((fromGeneratorOpen E p hS n).isIso_iff_finrank_comp_eq (structureMap E p hS n)).mpr
  rw [fromGeneratorOpen_structureMap]
  exact funext fun s ↦ (hrank s).trans (finrank E p hS n s).symm

end
end IgusaPrimitiveDivisor
