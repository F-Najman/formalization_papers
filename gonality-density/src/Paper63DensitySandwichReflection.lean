import DensityMordellLangArithmeticPointedHeight
import DensityClosedPointAbel

/-! # Reflecting a closed-point class in a Mordell–Lang coset -/

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity

namespace Paper63

noncomputable section

local notation "S" => Spec (CommRingCat.of ℚ)
local notation "T" => 𝟙_ (Over S)

private theorem lift_rational_coset_point {J : AbelianVariety ℚ} (B : RationalAbelianCoset J)
    (x : T ⟶ J.toOver)
    (hx : x.left (IsLocalRing.closedPoint ℚ) ∈ Set.range B.embedding.left) :
    ∃ y : T ⟶ B.A.toOver, y ≫ B.embedding = x := by
  have : Subsingleton ↥(T).left := inferInstanceAs (Subsingleton ↥S)
  have hx' : Set.range x.left ⊆ Set.range B.embedding.left := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℚ)]
    exact hx
  have : IsReduced (T).left := inferInstanceAs (IsReduced S)
  obtain ⟨z, hz, _⟩ := existsUnique_lift_closedImmersion_of_range_subset x.left B.embedding.left hx'
  refine ⟨Over.homMk z ?_, Over.OverMorphism.ext hz⟩
  rw [← Over.w B.embedding, ← Category.assoc, hz]
  exact Over.w x

variable {C : Scheme} [C.Over S] [C.IsCurveOver ℚ]
  [SmoothOfRelativeDimension 1 (C ↘ S)] [GeometricallyConnected (C ↘ S)]
  [HasPicardScheme (C ↘ S)] [HasPicardComponent (C ↘ S) 0]
  [IsProper (picardComponent (C ↘ S) 0).hom]
  [GeometricallyIntegral (picardComponent (C ↘ S) 0).hom]
  {d : ℕ} [HasPicardComponent (C ↘ S) (d : ℤ)]

local notation "f" => C ↘ S
local notation "J" => picardComponent f 0
local notation "P" => picardComponent f (d : ℤ)
local notation "Q" => picardScheme f
local notation "j₀" => picardComponentι f 0
local notation "j₁" => picardComponentι f (d : ℤ)

local instance : Smooth f := SmoothOfRelativeDimension.smooth 1 f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Infinitely many degree-`d` closed points give two distinct points whose
reflected divisor class remains in any closed locus containing the given points. -/
theorem exists_closedPoint_reflection_mem
    (hinf : Infinite (ClosedPointsOfDegree (k := ℚ) (X := C) d))
    {W : Set (Q).left} (hW : IsClosed W)
    (hWpts : Set.range (closedPointPicardPoint (k := ℚ) (X := C) (d := d)) ⊆ W) :
    ∃ x y : ClosedPointsOfDegree (k := ℚ) (X := C) d, x ≠ y ∧
      ((closedPointPicardSection x * closedPointPicardSection x) *
        (closedPointPicardSection y)⁻¹).left (IsLocalRing.closedPoint ℚ) ∈ W := by
  classical
  let : Infinite (ClosedPointsOfDegree (k := ℚ) (X := C) d) := hinf
  let a := closedPointPicardDegreeSection
    (Classical.arbitrary (ClosedPointsOfDegree (k := ℚ) (X := C) d))
  let e := picardDegreeTranslation a
  let s := e.hom ≫ j₁
  let p (x : ClosedPointsOfDegree (k := ℚ) (X := C) d) : T ⟶ J :=
    closedPointPicardDegreeSection x ≫ e.inv
  have hp (x : ClosedPointsOfDegree (k := ℚ) (X := C) d) :
      p x ≫ s = closedPointPicardSection x := by
    change (closedPointPicardDegreeSection x ≫ e.inv) ≫ e.hom ≫ j₁ = _
    rw [Category.assoc, Iso.inv_hom_id_assoc, closedPointPicardDegreeSection_comp]
  let Z := s.left ⁻¹' W
  have hZ : IsClosed Z := hW.preimage s.left.continuous
  obtain ⟨n, c, hc, hcov⟩ :=
    numberField_mordellLangRationalCosetCover (picardJacobian (X := C) (K := ℚ)) Z hZ
  have hx (x : ClosedPointsOfDegree (k := ℚ) (X := C) d) :
      ∃ i : Fin n, (p x).left (IsLocalRing.closedPoint ℚ) ∈ Set.range (c i).embedding.left := by
    refine Set.mem_iUnion.mp (hcov ⟨?_, ⟨p x, rfl⟩⟩)
    change (p x ≫ s).left (IsLocalRing.closedPoint ℚ) ∈ W
    rw [hp]
    exact hWpts (Set.mem_range_self x)
  choose i hi using hx
  have hnot : ¬ Function.Injective i := fun hi' ↦
    not_finite_iff_infinite.mpr hinf (Finite.of_injective i hi')
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnot
  let B := c (i x)
  obtain ⟨u, hu⟩ := lift_rational_coset_point B (p x) (hi x)
  have hy : (p y).left (IsLocalRing.closedPoint ℚ) ∈ Set.range B.embedding.left := by
    have hR : Set.range (c (i y)).embedding.left = Set.range B.embedding.left :=
      congrArg (fun k : Fin n ↦ Set.range (c k).embedding.left) hxy.symm
    exact hR ▸ hi y
  obtain ⟨v, hv⟩ := lift_rational_coset_point B (p y) hy
  let r := B.embedding ≫ s
  have hux : u ≫ r = closedPointPicardSection x := by rw [← Category.assoc, hu, hp]
  have hvy : v ≫ r = closedPointPicardSection y := by rw [← Category.assoc, hv, hp]
  let j := B.inclusion ≫ j₀
  let b := (B.origin ≫ j₀) * (a ≫ j₁)
  have heval (a' : T ⟶ B.A.toOver) : a' ≫ r = (a' ≫ j) * b := by
    have h₁ : a' ≫ B.embedding = B.origin * (a' ≫ B.inclusion) := by
      rw [RationalAbelianCoset.embedding, ← Category.assoc, comp_leftTranslation_hom,
        show toUnit T = 𝟙 T from toUnit_unique _ _, Category.id_comp]
    have h₂ (m : T ⟶ J) : m ≫ s = (m ≫ j₀) * (a ≫ j₁) := by
      change m ≫ e.hom ≫ j₁ = _
      rw [show e.hom = orbitMap J a from rfl, ← Category.assoc, comp_orbitMap,
        smul_comp_picardComponentι, show toUnit T = 𝟙 T from toUnit_unique _ _, Category.id_comp]
    change a' ≫ B.embedding ≫ s = _
    rw [← Category.assoc, h₂, h₁, MonObj.mul_comp]
    simp only [j, b, Category.assoc]
    rw [_root_.mul_comm (B.origin ≫ j₀) (a' ≫ B.inclusion ≫ j₀), _root_.mul_assoc]
  let w := (u * u) * v⁻¹
  have hw : w ≫ r = ((u ≫ r) * (u ≫ r)) * (v ≫ r)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    simp only [heval, w, MonObj.mul_comp, GrpObj.inv_comp]
    calc
      _ = ((v ≫ j)⁻¹ * (v ≫ j)) * ((u ≫ j) * b) * ((u ≫ j) * b) := by ac_rfl
      _ = _ := by simp [_root_.mul_assoc]
  refine ⟨x, y, hne, ?_⟩
  rw [← hux, ← hvy, ← hw]
  change s.left (B.embedding.left (w.left (IsLocalRing.closedPoint ℚ))) ∈ W
  exact hc (i x) (Set.mem_range_self (w.left (IsLocalRing.closedPoint ℚ)))

end
end Paper63

#print axioms Paper63.exists_closedPoint_reflection_mem
