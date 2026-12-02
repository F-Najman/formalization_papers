import DensityMordellLangSegreTwistRatios
import DensityMordellLangSegreTwistFrames
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-! # Pullback of the degree-one twisting sheaf by the actual Segre morphism -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ τ : Type u} [Field k]

local notation "PGrad[" α "]" => MvPolynomial.homogeneousSubmodule α k
local notation "P[" α "]" => Proj PGrad[α]
local notation "baseMap[" α "]" => Proj.toSpecCoeff PGrad[α]
local notation "O1[" α "]" => Proj.twistingSheaf PGrad[α] 1
local notation "PB" f => Scheme.Modules.pullback f

private theorem coordinateDegreeOne {α : Type u} (i : α) : (MvPolynomial.X i : MvPolynomial α k) ∈
    PGrad[α] 1 := (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)

private theorem iSup_coordinateOpen_eq_top (α : Type u) :
    ⨆ i : α, segreCoordinateOpen (k := k) i = ⊤ :=
  Proj.iSup_basicOpen_eq_top PGrad[α] (MvPolynomial.X : α → MvPolynomial α k)
    (MvPolynomial.irrelevant_eq_span_X α k).le

private theorem isInvertible_coordinateTwist (α : Type u) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P[α]) (O1[α]) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top MvPolynomial.X coordinateDegreeOne
    (iSup_coordinateOpen_eq_top α) 1

/-- The global degree-one section corresponding to a coordinate of the polynomial Proj. -/
private def polynomialCoordinateSection {α : Type u} (i : α) : Γ(O1[α], ⊤) :=
  Proj.toTwistingSheaf PGrad[α] rfl ⊤ ⟨MvPolynomial.X i, coordinateDegreeOne i⟩

private theorem nonvanishingLocus_polynomialCoordinateSection {α : Type u} (i : α) :
    letI := isInvertible_coordinateTwist (k := k) α
    (O1[α]).nonvanishingLocus (polynomialCoordinateSection (k := k) i) =
      segreCoordinateOpen (k := k) i :=
  Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf MvPolynomial.X coordinateDegreeOne
    (iSup_coordinateOpen_eq_top α) 1 ⟨MvPolynomial.X i, coordinateDegreeOne i⟩

private theorem restrict_polynomialCoordinateSection {α : Type u} (i j : α) :
    (O1[α]).presheaf.map (segreCoordinateOpen (k := k) i).leTop.op
        (polynomialCoordinateSection (k := k) j) =
      segreCoordinateRatio (k := k) i j •
        (O1[α]).presheaf.map (segreCoordinateOpen (k := k) i).leTop.op
          (polynomialCoordinateSection (k := k) i) := by
  let U := segreCoordinateOpen (k := k) i
  let c := Proj.twistingSheaf.chartGenerator (1 : ℤ) (MvPolynomial.X i)
    (coordinateDegreeOne (k := k) i) U le_rfl
  have h (l : α) : (O1[α]).presheaf.map U.leTop.op (polynomialCoordinateSection (k := k) l) =
      segreCoordinateRatio (k := k) i l • c := by
    let z : PGrad[α] 1 := ⟨MvPolynomial.X l, coordinateDegreeOne l⟩
    calc
      _ = Proj.toTwistingSheaf PGrad[α] (j := 1) rfl U z := rfl
      _ = _ := by
        rw [Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 z (coordinateDegreeOne (k := k) i)]
        rfl
  rw [h j, h i]
  have hi : segreCoordinateRatio (k := k) i i = 1 := by
    change (Proj.awayToSection PGrad[α] (MvPolynomial.X i)).hom
      (TauCeti.MvPolynomial.awayXRatio (R := k) i i) = 1
    rw [TauCeti.MvPolynomial.awayXRatio_self, map_one]
  rw [hi, one_smul]

private abbrev pullbackCoordinateSection {α : Type u} {X : Scheme.{u}}
    (a : X ⟶ P[α]) (i : α) : Γ((PB a).obj (O1[α]), ⊤) :=
  a.pullbackSectionsLE (O1[α]) ⊤ ⊤ a.preimage_top.ge (polynomialCoordinateSection (k := k) i)

private theorem pullbackCoordinateSection_restrict {α : Type u} {X : Scheme.{u}}
    (a : X ⟶ P[α]) (W : X.Opens) (i j : α)
    (hW : W ≤ a ⁻¹ᵁ segreCoordinateOpen (k := k) i) :
    ((PB a).obj (O1[α])).presheaf.map W.leTop.op (pullbackCoordinateSection a j) =
      (a.appLE (segreCoordinateOpen i) W hW).hom (segreCoordinateRatio i j) •
        ((PB a).obj (O1[α])).presheaf.map W.leTop.op (pullbackCoordinateSection a i) := by
  have h (l : α) :
      ((PB a).obj (O1[α])).presheaf.map W.leTop.op (pullbackCoordinateSection a l) =
        a.pullbackSectionsLE (O1[α]) (segreCoordinateOpen i) W hW
          ((O1[α]).presheaf.map (segreCoordinateOpen (k := k) i).leTop.op
            (polynomialCoordinateSection (k := k) l)) := by
    refine (a.presheaf_map_pullbackSectionsLE (O1[α]) ⊤ ⊤ a.preimage_top.ge W.leTop _).trans ?_
    exact (a.pullbackSectionsLE_map (O1[α]) ⊤ W (hV := by simp)
      (segreCoordinateOpen (k := k) i).leTop hW _).symm
  rw [h j, h i, restrict_polynomialCoordinateSection i j, map_smulₛₗ]

section Segre

local notation "PQ" => pullback (baseMap[σ]) (baseMap[τ])
local notation "pX" => pullback.fst (baseMap[σ]) (baseMap[τ])
local notation "pY" => pullback.snd (baseMap[σ]) (baseMap[τ])
local notation "SMap" => Proj.segre (σ := σ) (τ := τ) k
local notation "MS" => (PB (SMap)).obj (O1[(σ × τ)])
local notation "MX" => (PB (pX)).obj (O1[σ])
local notation "MY" => (PB (pY)).obj (O1[τ])
local notation "NS" => (MX) ⊗ (MY)

set_option maxHeartbeats 7100000 in
/-- The actual degree-one twisting sheaf pulls back along Segre to the tensor product of its
two factor twists. The construction sends each pulled-back coordinate to the tensor of the
corresponding factor coordinates. -/
theorem nonempty_segrePullbackTwistingSheafOneIso :
    Nonempty ((MS) ≅ (NS)) := by
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P[σ]) (O1[σ]) :=
    isInvertible_coordinateTwist σ
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P[τ]) (O1[τ]) :=
    isInvertible_coordinateTwist τ
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P[(σ × τ)]) (O1[(σ × τ)]) :=
    isInvertible_coordinateTwist (σ × τ)
  let U : σ × τ → (PQ).Opens := fun ij ↦ segreBox (k := k) ij.1 ij.2
  have hUeq (ij : σ × τ) : U ij = (SMap) ⁻¹ᵁ segreCoordinateOpen (k := k) ij := by
    obtain ⟨i,j⟩ := ij
    exact (Proj.segre_preimage_basicOpen k i j).symm
  have hCover : ⨆ ij, U ij = ⊤ := by
    simp only [hUeq, ← (SMap).preimage_iSup, iSup_coordinateOpen_eq_top,
      Scheme.Hom.preimage_top]
  let s : σ × τ → Γ(MS, ⊤) := fun ij ↦ pullbackCoordinateSection (SMap) ij
  let t : σ × τ → Γ(NS, ⊤) := fun ij ↦
    tmulRight (MX) (pullbackCoordinateSection (pY) ij.2) (pullbackCoordinateSection (pX) ij.1)
  have hS (ij : σ × τ) : U ij ≤ (MS).nonvanishingLocus (s ij) := by
    change U ij ≤ (MS).nonvanishingLocus (pullbackCoordinateSection (SMap) ij)
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq,
      nonvanishingLocus_polynomialCoordinateSection, hUeq]
  have hT (ij : σ × τ) : U ij ≤ (NS).nonvanishingLocus (t ij) := by
    change U ij ≤ (NS).nonvanishingLocus
      (tmulRight (MX) (pullbackCoordinateSection (pY) ij.2) (pullbackCoordinateSection (pX) ij.1))
    rw [nonvanishingLocus_tmulRight, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq, top_inf_eq,
      nonvanishingLocus_polynomialCoordinateSection, nonvanishingLocus_polynomialCoordinateSection]
    exact le_rfl
  have hRatio (ij kl : σ × τ) :
      ∃ r : Γ(PQ, U ij),
        (MS).presheaf.map (U ij).leTop.op (s kl) =
          r • (MS).presheaf.map (U ij).leTop.op (s ij) ∧
        (NS).presheaf.map (U ij).leTop.op (t kl) =
          r • (NS).presheaf.map (U ij).leTop.op (t ij) := by
    obtain ⟨i,j⟩ := ij
    obtain ⟨a,b⟩ := kl
    let W := U (i,j)
    let r₁ := (pX).appLE (segreCoordinateOpen i) W
      (show W ≤ (pX) ⁻¹ᵁ segreCoordinateOpen i from inf_le_left) (segreCoordinateRatio i a)
    let r₂ := (pY).appLE (segreCoordinateOpen j) W
      (show W ≤ (pY) ⁻¹ᵁ segreCoordinateOpen j from inf_le_right) (segreCoordinateRatio j b)
    refine ⟨r₁ * r₂, ?_, ?_⟩
    · exact (pullbackCoordinateSection_restrict (SMap) W (i,j) (a,b) (hUeq _).le).trans
        (congrArg (· • (MS).presheaf.map W.leTop.op (s (i,j)))
          (segreCoordinateRatio_pullback (k := k) i a j b))
    · change (NS).presheaf.map W.leTop.op
        (tmulRight (MX) (pullbackCoordinateSection (pY) b) (pullbackCoordinateSection (pX) a)) = _
      rw [map_tmulRight, pullbackCoordinateSection_restrict (pX) W i a inf_le_left,
        pullbackCoordinateSection_restrict (pY) W j b inf_le_right, tmulRight_smul, LinearMap.map_smul,
        ← mul_smul]
      change (r₂ * r₁) • _ = (r₁ * r₂) • _
      rw [mul_comm r₂ r₁]
      congr 1
      exact (map_tmulRight (MX) W.leTop _ _).symm
  exact nonempty_iso_of_matchingFrames U hCover s t hS hT hRatio
    (fun ij ↦ isAffineOpen_segreBox ij.1 ij.2)

end Segre

#print axioms nonempty_segrePullbackTwistingSheafOneIso

end
end GonalityDensity
