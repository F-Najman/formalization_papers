import DensityCubeProductCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Segre
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Degree-zero coordinate ratios for the actual Segre morphism -/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MvPolynomial
open TauCeti TauCeti.AlgebraicGeometry
open HomogeneousLocalization
open scoped TensorProduct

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
local notation "R[" α "," i "]" => Away PGrad[α] (MvPolynomial.X i)

private theorem polynomialDegreeOne {α : Type u} (i : α) : (X i : MvPolynomial α k) ∈ PGrad[α] 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)

/-- The standard open determined by a coordinate. -/
abbrev segreCoordinateOpen {α : Type u} (i : α) : (P[α]).Opens :=
  Proj.basicOpen PGrad[α] (X i)

/-- The regular function obtained by dividing a coordinate by the one defining the open. -/
abbrev segreCoordinateRatio {α : Type u} (i j : α) :
    Γ(P[α], segreCoordinateOpen (k := k) i) :=
  Proj.awayToSection PGrad[α] (X i) (TauCeti.MvPolynomial.awayXRatio i j)

private abbrev coordinateChart {α : Type u} (i : α) : Spec (.of R[α, i]) ⟶ P[α] :=
  Proj.awayι PGrad[α] (X i) (polynomialDegreeOne i) one_pos

private theorem top_le_preimage_coordinateChart {α : Type u} (i : α) :
    ⊤ ≤ coordinateChart (k := k) i ⁻¹ᵁ segreCoordinateOpen (k := k) i := by
  intro x _
  have hx : coordinateChart (k := k) i x ∈ (coordinateChart (k := k) i).opensRange := ⟨x, rfl⟩
  change coordinateChart (k := k) i x ∈ segreCoordinateOpen (k := k) i
  simpa only [coordinateChart, Proj.opensRange_awayι] using hx

private theorem awayToSection_comp_coordinateChart {α : Type u} (i : α)
    (h : ⊤ ≤ coordinateChart (k := k) i ⁻¹ᵁ segreCoordinateOpen (k := k) i) :
    Proj.awayToSection PGrad[α] (X i) ≫
      (coordinateChart (k := k) i).appLE (segreCoordinateOpen (k := k) i) ⊤ h =
      (Scheme.ΓSpecIso _).inv := by
  have hIso := (Proj.basicOpenIsoAway PGrad[α] _ (polynomialDegreeOne i) one_pos).isIso_hom
  rw [Proj.basicOpenIsoAway_hom] at hIso
  rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
  refine IsIso.eq_inv_of_inv_hom_id ?_
  rw [← cancel_mono (segreCoordinateOpen (k := k) i).topIso.inv]
  simp only [Category.assoc, Category.id_comp]
  rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom PGrad[α] _
      (polynomialDegreeOne i) one_pos, Scheme.Hom.app_eq_appLE]
  refine (Scheme.Hom.appLE_comp_appLE _ (coordinateChart (k := k) i) _ ⊤ _ h le_rfl).trans ?_
  simp only [coordinateChart, Proj.awayι, Iso.hom_inv_id_assoc]
  rfl

private theorem specMap_appTop_ΓSpecIso_inv {A B : Type u} [CommRing A] [CommRing B]
    (f : B →+* A) (a : B) :
    (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (.of B)).inv a) =
      (Scheme.ΓSpecIso (.of A)).inv (f a) := by
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)).symm a

private theorem pullbackRatio_over_tensorChart {α A : Type u} [CommRing A]
    {X : Scheme.{u}} (W : X.Opens)
    (g : X ⟶ P[α]) (m : Spec (.of A) ⟶ X) (i j : α)
    (hm : ⊤ ≤ m ⁻¹ᵁ W) (hg : W ≤ g ⁻¹ᵁ segreCoordinateOpen i)
    (φ : R[α, i] →+* A)
    (hc : m ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ coordinateChart (k := k) i) :
    m.appLE W ⊤ hm (g.appLE (segreCoordinateOpen i) W hg (segreCoordinateRatio i j)) =
      (Scheme.ΓSpecIso (.of A)).inv (φ (TauCeti.MvPolynomial.awayXRatio i j)) := by
  let B := segreCoordinateOpen (k := k) i
  let b := segreCoordinateRatio (k := k) i j
  let ψ := Spec.map (CommRingCat.ofHom φ)
  let cChart := coordinateChart (k := k) i
  have h₀ : ⊤ ≤ (m ≫ g) ⁻¹ᵁ B := hm.trans (Set.preimage_mono hg)
  have h₁ : ⊤ ≤ (ψ ≫ cChart) ⁻¹ᵁ B := hc ▸ h₀
  let hcB := top_le_preimage_coordinateChart (k := k) i
  calc
    _ = (m ≫ g).appLE B ⊤ h₀ b :=
      ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE m g B W ⊤ hg hm) b
    _ = (ψ ≫ cChart).appLE B ⊤ h₁ b :=
      ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ hc B ⊤ h₀ h₁) b
    _ = ψ.appLE ⊤ ⊤ ψ.preimage_top.ge (cChart.appLE B ⊤ hcB b) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE ψ cChart B ⊤ ⊤ hcB ψ.preimage_top.ge) b).symm
    _ = _ := by
      have hm' := ConcreteCategory.congr_hom (awayToSection_comp_coordinateChart i hcB)
        (TauCeti.MvPolynomial.awayXRatio (R := k) i j)
      change cChart.appLE B ⊤ hcB b =
        (Scheme.ΓSpecIso (.of R[α, i])).inv (TauCeti.MvPolynomial.awayXRatio i j) at hm'
      have hTop : ψ.appLE ⊤ ⊤ ψ.preimage_top.ge = ψ.appTop :=
        Scheme.Hom.appLE_eq_app (Spec.map (CommRingCat.ofHom φ)) (U := ⊤)
      rw [hm', hTop]
      exact specMap_appTop_ΓSpecIso_inv φ _

local notation "PQ" => pullback (baseMap[σ]) (baseMap[τ])
local notation "pX" => pullback.fst (baseMap[σ]) (baseMap[τ])
local notation "pY" => pullback.snd (baseMap[σ]) (baseMap[τ])
local notation "SMap" => Proj.segre (σ := σ) (τ := τ) k

/-- The product open over two selected coordinates. -/
def segreBox (i : σ) (j : τ) : (PQ).Opens :=
  (pX) ⁻¹ᵁ segreCoordinateOpen i ⊓ (pY) ⁻¹ᵁ segreCoordinateOpen j

private abbrev segreTensorChart (i : σ) (j : τ) : Spec (.of (R[σ, i] ⊗[k] R[τ, j])) ⟶ (PQ) :=
  tensorProductChart (IsPullback.of_hasPullback (baseMap[σ]) (baseMap[τ]))
    (iA := coordinateChart i) (iB := coordinateChart j) (iC := 𝟙 _)
    (by rw [Category.comp_id, coordinateChart, Proj.awayι_toSpecCoeff])
    (by rw [Category.comp_id, coordinateChart, Proj.awayι_toSpecCoeff])

private theorem opensRange_segreTensorChart (i : σ) (j : τ) :
    (segreTensorChart (k := k) i j).opensRange = segreBox (k := k) i j := by
  apply Opens.ext
  change Set.range (segreTensorChart (k := k) i j) = _
  rw [range_tensorProductChart_of_hasPullback, ← Scheme.Hom.coe_opensRange,
    ← Scheme.Hom.coe_opensRange]
  change ((pX) ⁻¹' ↑(coordinateChart (k := k) i).opensRange) ∩
    ((pY) ⁻¹' ↑(coordinateChart (k := k) j).opensRange) = _
  simp only [coordinateChart, Proj.opensRange_awayι]
  rfl

/-- Each product box of two standard opens is affine. -/
theorem isAffineOpen_segreBox (i : σ) (j : τ) : IsAffineOpen (segreBox (k := k) i j) :=
  (opensRange_segreTensorChart (k := k) i j) ▸
    isAffineOpen_opensRange (segreTensorChart (k := k) i j)

private theorem injective_appLE_top_of_opensRange_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (W : Y.Opens) (h : f.opensRange = W) (hW : ⊤ ≤ f ⁻¹ᵁ W) :
    Function.Injective (f.appLE W ⊤ hW) := by
  have he : f ''ᵁ (⊤ : X.Opens) = W := f.image_top_eq_opensRange.trans h
  clear h
  subst W
  simpa only [Scheme.Hom.appIso_hom'] using
    (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).hom).injective

set_option maxHeartbeats 3700000 in
/-- The normalized Segre coordinate ratio is the product of the two normalized factor
ratios on the actual scheme-theoretic product open. -/
theorem segreCoordinateRatio_pullback (i k₀ : σ) (j l₀ : τ) :
    (SMap).appLE (segreCoordinateOpen (i, j)) (segreBox (k := k) i j)
        (by rw [Proj.segre_preimage_basicOpen]; exact le_rfl)
        (segreCoordinateRatio (i, j) (k₀, l₀)) =
      (pX).appLE (segreCoordinateOpen i) (segreBox (k := k) i j) inf_le_left
        (segreCoordinateRatio i k₀) *
      (pY).appLE (segreCoordinateOpen j) (segreBox (k := k) i j) inf_le_right
        (segreCoordinateRatio j l₀) := by
  let W := segreBox (k := k) i j
  let m := segreTensorChart (k := k) i j
  let e := (Scheme.ΓSpecIso (.of (R[σ, i] ⊗[k] R[τ, j]))).inv
  have hm : ⊤ ≤ m ⁻¹ᵁ W := by
    intro x _
    have hx : m x ∈ m.opensRange := ⟨x, rfl⟩
    change m x ∈ W
    have hEq : m.opensRange = W := opensRange_segreTensorChart (k := k) i j
    rwa [← hEq]
  have hmI : IsOpenImmersion m := inferInstance
  apply injective_appLE_top_of_opensRange_eq m W (opensRange_segreTensorChart (k := k) i j) hm
  rw [map_mul]
  let φ₁ : R[σ, i] →+* (R[σ, i] ⊗[k] R[τ, j]) := Algebra.TensorProduct.includeLeftRingHom
  let φ₂ : R[τ, j] →+* (R[σ, i] ⊗[k] R[τ, j]) := (Algebra.TensorProduct.includeRight
    (R := k) (A := R[σ, i]) (B := R[τ, j])).toRingHom
  have hf₁ : m ≫ (pX) = Spec.map (CommRingCat.ofHom φ₁) ≫ coordinateChart (k := k) i :=
    tensorProductChart_fst _ _ _
  have hf₂ : m ≫ (pY) = Spec.map (CommRingCat.ofHom φ₂) ≫ coordinateChart (k := k) j :=
    tensorProductChart_snd _ _ _
  let XEval := (Proj.segreTensorEval k i j).toRingHom
  have hX : XEval (MvPolynomial.X (i, j)) = 1 := by
    simp [XEval, ← Algebra.TensorProduct.one_def]
  let φ := Away.lift PGrad[(σ × τ)] XEval (show IsUnit (XEval (MvPolynomial.X (i, j))) by
    rw [hX]; exact isUnit_one)
  have hf : m ≫ (SMap) = Spec.map (CommRingCat.ofHom φ) ≫ coordinateChart (k := k) (i,j) :=
    Proj.tensorProductChart_segre k i j
  have hφ : φ (TauCeti.MvPolynomial.awayXRatio (R := k) (i,j) (k₀,l₀)) =
      TauCeti.MvPolynomial.awayXRatio i k₀ ⊗ₜ[k] TauCeti.MvPolynomial.awayXRatio j l₀ := by
    have h := DFunLike.congr_fun (XEval.lift_comp_aeval_awayXRatio (i,j) hX) (MvPolynomial.X (k₀,l₀))
    simpa only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
      XEval, Proj.segreTensorEval_X] using h
  have hA := pullbackRatio_over_tensorChart W (SMap) m (i,j) (k₀,l₀) hm
    (by rw [Proj.segre_preimage_basicOpen]; exact le_rfl) φ hf
  have hB := pullbackRatio_over_tensorChart W (pX) m i k₀ hm inf_le_left φ₁ hf₁
  have hC := pullbackRatio_over_tensorChart W (pY) m j l₀ hm inf_le_right φ₂ hf₂
  rw [hA, hB, hC, ← map_mul, hφ]
  change e (_ ⊗ₜ[k] _) = e ((_ ⊗ₜ[k] 1) * (1 ⊗ₜ[k] _))
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

#print axioms isAffineOpen_segreBox
#print axioms segreCoordinateRatio_pullback

end
end GonalityDensity
