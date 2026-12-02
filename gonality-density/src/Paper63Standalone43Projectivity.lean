import DensityCubeAbelianProjectivityAlgClosed
import DensityCubeAbelianProjectivityNormSectionOverField
import DensityCubeParameterNormBaseChange

/-! # A geometrically ample line-bundle class on an abelian variety

The norm-open construction gives a line-bundle class over the original
field. Rational parameter slices on the geometric base change show that
this class becomes ample over the algebraic closure.
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Paper63

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  (A : AbelianVariety k)

local notation "r" => Spec.algebraMap k K
local notation "AK" => A.baseChange K
local notation "f" => A.toOver.hom
local notation "fK" => (AK).toOver.hom
local notation "pA" => abelianParameterVarietyBaseChangeProj (K := K) A

/-- An abelian variety over any field has a ground-field line-bundle
class whose actual pullback to an algebraically closed extension is ample. -/
theorem exists_geometrically_ample_abelian_line :
    ∃ c : LineBundleClass A.toScheme, (LineBundleClass.pullback pA c).IsAmple := by
  obtain ⟨P⟩ := nonempty_abelianFiniteFlatParameter A
  obtain ⟨U, hU, hmem, -⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint A.toScheme ∈ (⊤ : A.toScheme.Opens) from trivial)
  let PK := abelianFiniteFlatParameterBaseChange (K := K) A P
  let VK := Spec (.of (Localization.Away PK.denominator))
  let b := Spec.algebraMap k (Localization.Away P.denominator)
  let bK := Spec.algebraMap K (Localization.Away PK.denominator)
  let TK := pullback bK fK
  let pT := abelianParameterNormTargetBaseChangeProj (K := K) A P
  let UK := pA ⁻¹ᵁ U
  have hpA : Surjective pA := by
    have hr : Surjective r :=
      ⟨fun x ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    exact MorphismProperty.pullback_fst f r hr
  have : IsAffineHom pA :=
    MorphismProperty.pullback_fst f r (isAffineHom_of_isAffine r)
  have hUK : IsAffineOpen UK := hU.preimage pA
  have hneK : (UK : Set (AK).toScheme).Nonempty := by
    obtain ⟨y, hy⟩ := hpA.surj (genericPoint A.toScheme)
    exact ⟨y, show pA y ∈ U from hy ▸ hmem⟩
  obtain ⟨L, s, hs⟩ := exists_abelianParameter_section_nonvanishingLocus_eq_normOpen_over_field
    A P hU ⟨_, hmem⟩
  obtain ⟨c, hc⟩ := exists_pullback_lineBundleClass_abelianFiniteFlatParameter A P
    (LineBundleClass.mk L)
  let LK : InvertibleSheaf TK := (InvertibleSheaf.pullback pT).obj L
  let sK : Γ(LK.obj, ⊤) :=
    pT.pullbackSectionsLE L.obj ⊤ ⊤ pT.preimage_top.ge s
  have hsK : LK.obj.nonvanishingLocus sK = abelianParameterNormOpen AK PK UK := by
    rw [← abelianParameterNormOpen_baseChange A P, ← hs]
    change LK.obj.nonvanishingLocus sK = pT ⁻¹ᵁ L.obj.nonvanishingLocus s
    exact (pT.nonvanishingLocus_pullbackSectionsLE
      ((pT).preimage_top.ge : ⊤ ≤ pT ⁻¹ᵁ ⊤) s).trans (top_inf_eq _)
  let I := {v : Spec (.of K) ⟶ VK // v ≫ bK = 𝟙 _}
  let a (i : I) := productPointSlice bK fK i.val i.property
  obtain ⟨v₀, hv₀, -⟩ := exists_abelianParameterNormOpen_slice_mem AK PK
    hneK (AK).isClosed_singleton_zeroPoint
  let i₀ : I := ⟨v₀, hv₀⟩
  have hcomp : pT ≫ pullback.snd b f = pullback.snd bK fK ≫ pA :=
    pullback.lift_snd _ _ _
  have hClass (i : I) : LineBundleClass.pullback (a i) (LineBundleClass.mk LK) =
      LineBundleClass.pullback pA c := by
    calc
      _ = LineBundleClass.pullback (a i)
          (LineBundleClass.pullback pT (LineBundleClass.pullback (pullback.snd b f) c)) := by
        rw [hc]
        exact congrArg (LineBundleClass.pullback (a i))
          (LineBundleClass.pullback_mk pT L).symm
      _ = LineBundleClass.pullback (a i ≫ pT ≫ pullback.snd b f) c := by
        simp only [LineBundleClass.pullback_comp]
      _ = _ := by
        rw [hcomp, ← Category.assoc,
          show a i ≫ pullback.snd bK fK = 𝟙 _ from productPointSlice_snd ..,
          Category.id_comp]
  refine ⟨c, ?_⟩
  rw [← hClass i₀]
  apply isAmple_pullback_of_affine_nonvanishing_family a i₀ LK sK
    (fun i ↦ (hClass i).trans (hClass i₀).symm)
  intro x hx
  obtain ⟨v, hv, hmem⟩ := exists_abelianParameterNormOpen_slice_mem AK PK hneK hx
  refine ⟨⟨v, hv⟩, ?_, ?_⟩
  · rw [hsK]
    exact hmem
  · rw [hsK]
    exact isAffineOpen_parameterSlice_preimage_normOpen AK PK hUK v hv

#print axioms exists_geometrically_ample_abelian_line

end
end Paper63
