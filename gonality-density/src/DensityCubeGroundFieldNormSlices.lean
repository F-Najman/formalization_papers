import DensityCubeParameterNormBaseChange
import DensityCubeGeometricParameterRationalDensity
import DensityCubeAffineOpenFieldDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The norm slices over an infinite ground field -/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (A : AbelianVariety k) (P : AbelianFiniteFlatParameter A)

local notation "r" => Spec.algebraMap k K
local notation "AK" => A.baseChange K
local notation "PK" => abelianFiniteFlatParameterBaseChange (K := K) A P
local notation "V" => Spec (.of (Localization.Away P.denominator))
local notation "VK" => Spec (.of (Localization.Away (PK).denominator))
local notation "b" => Spec.algebraMap k (Localization.Away P.denominator)
local notation "bK" => Spec.algebraMap K (Localization.Away (PK).denominator)
local notation "f" => A.toOver.hom
local notation "fK" => (AK).toOver.hom
local notation "Tgt" => (pullback (b) (f) : Scheme)
local notation "TgtK" => (pullback (bK) (fK) : Scheme)
local notation "e" => principalAffineBaseChangeIso (K := K) P.denominator
local notation "pV" => abelianParameterBaseChangeProj (K := K) A P
local notation "pA" => abelianParameterVarietyBaseChangeProj (K := K) A
local notation "pT" => abelianParameterNormTargetBaseChangeProj (K := K) A P

theorem abelianParameterSlice_baseChange
    (v : Spec (.of k) ⟶ V) (hv : v ≫ (b) = 𝟙 _)
    (vK : Spec (.of K) ⟶ VK) (hvK : vK ≫ (bK) = 𝟙 _)
    (hvp : vK ≫ pV = (r) ≫ v) :
    productPointSlice (bK) (fK) vK hvK ≫ pT = pA ≫
      productPointSlice (b) (f) v hv := by
  have ht : pT ≫ pullback.fst (b) (f) = pullback.fst (bK) (fK) ≫ pV := pullback.lift_fst _ _ _
  have hs : pT ≫ pullback.snd (b) (f) = pullback.snd (bK) (fK) ≫ pA := pullback.lift_snd _ _ _
  have hp : pA ≫ (f) = (fK) ≫ (r) := pullback.condition
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,ht,productPointSlice_fst,← Category.assoc,
      productPointSlice_fst,Category.assoc,hvp,← Category.assoc,← hp,Category.assoc]
  · rw [Category.assoc,Category.assoc,hs,productPointSlice_snd,← Category.assoc,
      productPointSlice_snd,Category.id_comp,Category.comp_id]

variable [hAlg : IsAlgClosed K]

include K hAlg in
/-- Every ground-field rational slice of the norm open of an affine open
is affine, by checking the actual geometric slice and descending affineness. -/
theorem isAffineOpen_parameterSlice_preimage_normOpen_over_field
    {U : A.toScheme.Opens} (hU : IsAffineOpen U)
    (v : Spec (.of k) ⟶ V) (hv : v ≫ (b) = 𝟙 _) :
    IsAffineOpen (productPointSlice (b) (f) v hv ⁻¹ᵁ abelianParameterNormOpen A P U) := by
  let vK : Spec (.of K) ⟶ VK := cubeBaseChangedPoint (r) v hv ≫ (e).inv
  have hef : (e).inv ≫ (bK) = pullback.snd (b) (r) := by
    change (e).inv ≫ Spec.algebraMap K (Localization.Away
      (MvPolynomial.map (algebraMap k K) P.denominator)) = _
    rw [← principalAffineBaseChangeIso_hom_snd (K := K) P.denominator]
    simp
  have hvK : vK ≫ (bK) = 𝟙 _ := by
    change (cubeBaseChangedPoint (r) v hv ≫ (e).inv) ≫ (bK) = 𝟙 _
    rw [Category.assoc,hef,cubeBaseChangedPoint_snd]
  have hvp : vK ≫ pV = (r) ≫ v := by
    change (cubeBaseChangedPoint (r) v hv ≫ (e).inv) ≫ (e).hom ≫ pullback.fst (b) (r) = _
    rw [Category.assoc,Iso.inv_hom_id_assoc,cubeBaseChangedPoint_fst]
  apply isAffineOpen_of_field_baseChange_preimage (K := K) (f)
  change IsAffineOpen (pA ⁻¹ᵁ _)
  rw [← Scheme.Hom.comp_preimage, ← abelianParameterSlice_baseChange A P v hv vK hvK hvp,
    Scheme.Hom.comp_preimage,abelianParameterNormOpen_baseChange A P]
  have hpA : IsAffineHom pA := MorphismProperty.pullback_fst (f) (r) (isAffineHom_of_isAffine (r))
  have hUK : IsAffineOpen (pA ⁻¹ᵁ U) := hU.preimage pA
  exact isAffineOpen_parameterSlice_preimage_normOpen AK PK hUK vK hvK

include K hAlg in
/-- The opens from ground-field rational parameter slices cover all closed
points when the ground field is infinite. -/
theorem exists_abelianParameterNormOpen_slice_mem_over_infinite [Infinite k]
    {U : A.toScheme.Opens} (hne : (U : Set A.toScheme).Nonempty)
    {x : A.toScheme} (hx : IsClosed ({x} : Set A.toScheme)) :
    ∃ (v : Spec (.of k) ⟶ V) (hv : v ≫ (b) = 𝟙 _),
      productPointSlice (b) (f) v hv x ∈ abelianParameterNormOpen A P U := by
  have hR : Surjective (r) := ⟨fun x => ⟨IsLocalRing.closedPoint K,Subsingleton.elim _ _⟩⟩
  have hp : Surjective pA := MorphismProperty.pullback_fst (f) (r) hR
  have hX : (pA ⁻¹' ({x} : Set A.toScheme)).Nonempty := by
    obtain ⟨y,hy⟩ := hp.surj x
    exact ⟨y,hy⟩
  have hclosed := hx.preimage ((pA).continuous)
  letI : JacobsonSpace (AK).toScheme := LocallyOfFiniteType.jacobsonSpace (fK)
  obtain ⟨xK,hxK',hxK⟩ := nonempty_inter_closedPoints hX hclosed.isLocallyClosed
  have hpx : pA xK = x := hxK'
  let UK := pA ⁻¹ᵁ U
  have hUK : (UK : Set (AK).toScheme).Nonempty := by
    obtain ⟨y,hy⟩ := hne
    obtain ⟨z,hz⟩ := hp.surj y
    exact ⟨z,by change pA z ∈ U; rw [hz]; exact hy⟩
  obtain ⟨v₀,hv₀,hgood⟩ := exists_abelianParameterNormOpen_slice_mem AK PK hUK hxK
  let a := (pointEquivClosedPoint (fK)).symm ⟨xK,hxK⟩
  have ha : a.val (IsLocalRing.closedPoint K) = xK :=
    congrArg Subtype.val ((pointEquivClosedPoint (fK)).apply_symm_apply ⟨xK,hxK⟩)
  let t : VK ⟶ TgtK := productPointSlice (fK) (bK) a.val a.property ≫
    (pullbackSymmetry (fK) (bK)).hom
  have ht : t ≫ pullback.fst (bK) (fK) = 𝟙 _ := by
    simp [t,pullbackSymmetry_hom_comp_fst]
  have hs : t ≫ pullback.snd (bK) (fK) = (bK) ≫ a.val := by
    simp [t,pullbackSymmetry_hom_comp_snd]
  have heq (v : Spec (.of K) ⟶ VK) (hv : v ≫ (bK) = 𝟙 _) :
      t (v (IsLocalRing.closedPoint K)) = productPointSlice (bK) (fK) v hv xK := by
    have h₀ : pullback.fst (bK) (fK) (t (v (IsLocalRing.closedPoint K))) =
        v (IsLocalRing.closedPoint K) := by
      change (v ≫ t ≫ pullback.fst (bK) (fK)) (IsLocalRing.closedPoint K) = _
      rw [ht,Category.comp_id]
    have h₁ : pullback.snd (bK) (fK) (t (v (IsLocalRing.closedPoint K))) = xK := by
      change (v ≫ t ≫ pullback.snd (bK) (fK)) (IsLocalRing.closedPoint K) = _
      rw [hs,← Category.assoc,hv,Category.id_comp,ha]
    exact (eq_productPointSlice_of_fst_mem_range (bK) (fK) v hv _ ⟨_,h₀.symm⟩).trans
      (congrArg (productPointSlice (bK) (fK) v hv) h₁)
  let O := t ⁻¹ᵁ abelianParameterNormOpen AK PK UK
  have hO : (O : Set VK).Nonempty := by
    refine ⟨v₀ (IsLocalRing.closedPoint K),?_⟩
    change t (v₀ (IsLocalRing.closedPoint K)) ∈ abelianParameterNormOpen AK PK UK
    rwa [heq v₀ hv₀]
  obtain ⟨v,hv,vK,hvK,hbase,hK⟩ := exists_geometric_parameter_point_from_ground_field
    (K := K) P.denominator P.denominator_ne_zero (U := O) hO
  have hvp : vK ≫ pV = (r) ≫ v := by
    change vK ≫ (e).hom ≫ pullback.fst (b) (r) = _
    rw [← Category.assoc,hbase,cubeBaseChangedPoint_fst]
  change t (vK (IsLocalRing.closedPoint K)) ∈ abelianParameterNormOpen AK PK UK at hK
  have hh : productPointSlice (bK) (fK) vK hvK xK ∈ abelianParameterNormOpen AK PK UK :=
    Eq.mp (congrArg (fun t' : TgtK => t' ∈ abelianParameterNormOpen AK PK UK) (heq vK hvK)) hK
  change productPointSlice (bK) (fK) vK hvK xK ∈
    abelianParameterNormOpen AK PK (pA ⁻¹ᵁ U) at hh
  rw [← abelianParameterNormOpen_baseChange A P] at hh
  change (productPointSlice (bK) (fK) vK hvK ≫ pT) xK ∈ abelianParameterNormOpen A P U at hh
  rw [abelianParameterSlice_baseChange A P v hv vK hvK hvp,Scheme.Hom.comp_apply,hpx] at hh
  exact ⟨v,hv,hh⟩

#print axioms isAffineOpen_parameterSlice_preimage_normOpen_over_field
#print axioms exists_abelianParameterNormOpen_slice_mem_over_infinite

end
end GonalityDensity
