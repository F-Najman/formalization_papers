import DensityMordellLangProjectiveSectionComparison
import DensityMordellLangPolynomialTwists
import DensityMordellLangProjectivePowerHeight
import DensityMordellLangProjectiveBasepoint

/-! # Homogeneous formulas from comparison of line bundles on a closed subscheme -/

open CategoryTheory AlgebraicGeometry MvPolynomial TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace GonalityDensity

universe u

noncomputable section

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {ι μ : Type u}
variable {τ : Type*}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule ι k
local notation "B" => MvPolynomial.homogeneousSubmodule μ k

set_option backward.isDefEq.respectTransparency false in
private theorem exists_eval_eq_smul_of_twistIso
    {Y : Scheme.{u}} (f : Y ⟶ Proj A) (g : Y ⟶ Proj B)
    {d e : ℕ} (p : τ → A d) (s : τ → B e)
    (iso : (pullback f).obj (Proj.twistingSheaf A (d : ℤ)) ≅
      (pullback g).obj (Proj.twistingSheaf B (e : ℤ)))
    (hSections : ∀ j,
      iso.hom.app ⊤ (f.pullbackSections (Proj.twistingSheaf A (d : ℤ)) ⊤
        (Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤ (p j))) =
      g.pullbackSections (Proj.twistingSheaf B (e : ℤ)) ⊤
        (Proj.toTwistingSheaf B (rfl : (e : ℤ) = e) ⊤ (s j)))
    (q : Spec (.of L) ⟶ Y)
    (a : ι → L) (ha : a ≠ 0) (b : μ → L) (hb : b ≠ 0)
    (hA : q ≫ f = polynomialProjectivePointOver (k := k) a ha)
    (hB : q ≫ g = polynomialProjectivePointOver (k := k) b hb)
    (hNZ : ∃ j, MvPolynomial.aeval b (s j).val ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ (fun j ↦ MvPolynomial.aeval a (p j).val) =
      c • (fun j ↦ MvPolynomial.aeval b (s j).val) := by
  let F := Proj.twistingSheaf A (d : ℤ)
  let G := Proj.twistingSheaf B (e : ℤ)
  let cF := ((pullbackCongr hA).app F).symm ≪≫ ((pullbackComp q f).app F).symm
  let cG := ((pullbackCongr hB).app G).symm ≪≫ ((pullbackComp q g).app G).symm
  let E := cF ≪≫ (pullback q).mapIso iso ≪≫ cG.symm
  refine exists_eval_eq_smul_of_projectiveSectionPullbackIso a ha b hb p s hNZ E ?_
  intro j
  simp only [Scheme.Hom.pullbackSectionsLE_top]
  let u := Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤ (p j)
  let v := Proj.toTwistingSheaf B (rfl : (e : ℤ) = e) ⊤ (s j)
  have hF : cF.hom.app ⊤
      ((polynomialProjectivePointOver (k := k) a ha).pullbackSections F ⊤ u) =
      q.pullbackSections ((pullback f).obj F) ⊤ (f.pullbackSections F ⊤ u) :=
    Scheme.Hom.pullbackSections_comp_of_eq f F q hA u
  have hG : cG.hom.app ⊤
      ((polynomialProjectivePointOver (k := k) b hb).pullbackSections G ⊤ v) =
      q.pullbackSections ((pullback g).obj G) ⊤ (g.pullbackSections G ⊤ v) :=
    Scheme.Hom.pullbackSections_comp_of_eq g G q hB v
  have hN : ((pullback q).map iso.hom).app ⊤
      (q.pullbackSections ((pullback f).obj F) ⊤ (f.pullbackSections F ⊤ u)) =
      q.pullbackSections ((pullback g).obj G) ⊤ (iso.hom.app ⊤ (f.pullbackSections F ⊤ u)) :=
    q.pullbackSections_naturality ((pullback f).obj F) ⊤ iso.hom
      (f.pullbackSections F ⊤ u)
  have hS : iso.hom.app ⊤ (f.pullbackSections F ⊤ u) = g.pullbackSections G ⊤ v :=
    hSections j
  change E.hom.app ⊤
      ((polynomialProjectivePointOver (k := k) a ha).pullbackSections F ⊤ u) =
      (polynomialProjectivePointOver (k := k) b hb).pullbackSections G ⊤ v
  unfold E
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [hF]
  have hSq := congrArg (fun r : Γ((pullback g).obj G, ⊤) ↦
    q.pullbackSections ((pullback g).obj G) ⊤ r) hS
  have hCompare := congrArg (fun r : Γ((pullback q).obj ((pullback g).obj G), ⊤) ↦
    cG.inv.app ⊤ r) (hN.trans (hSq.trans hG.symm))
  exact hCompare.trans (ConcreteCategory.congr_hom
    (congrArg (fun z ↦ Hom.app z ⊤) cG.hom_inv_id) _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A comparison of pullback twists on a closed subscheme lifts the target's homogeneous
coordinates to ambient polynomials of any source degree where the restriction map is surjective.
On points over every extension field their coordinates agree up to a nonzero scalar. -/
theorem exists_projectiveForms_of_pulledBackTwistIso
    (I : (Proj A).IdealSheafData) (g : I.subscheme ⟶ Proj B)
    {d e : ℕ}
    (hLift : Function.Surjective
      (I.subschemeι.pullbackSections (Proj.twistingSheaf A (d : ℤ)) ⊤ ∘
        (Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤)))
    (iso : (pullback I.subschemeι).obj (Proj.twistingSheaf A (d : ℤ)) ≅
      (pullback g).obj (Proj.twistingSheaf B (e : ℤ)))
    (s : τ → B e) :
    ∃ p : τ → A d,
      (∀ j, iso.hom.app ⊤ (I.subschemeι.pullbackSections (Proj.twistingSheaf A (d : ℤ)) ⊤
        (Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤ (p j))) =
        g.pullbackSections (Proj.twistingSheaf B (e : ℤ)) ⊤
          (Proj.toTwistingSheaf B (rfl : (e : ℤ) = e) ⊤ (s j))) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (q : Spec (.of L) ⟶ I.subscheme)
      (a : ι → L) (ha : a ≠ 0) (b : μ → L) (hb : b ≠ 0),
      q ≫ I.subschemeι = polynomialProjectivePointOver (k := k) a ha →
      q ≫ g = polynomialProjectivePointOver (k := k) b hb →
      (∃ j, MvPolynomial.aeval b (s j).val ≠ 0) →
      ∃ c : L, c ≠ 0 ∧ (fun j ↦ MvPolynomial.aeval a (p j).val) =
        c • (fun j ↦ MvPolynomial.aeval b (s j).val) := by
  choose p hp using fun j ↦ hLift (iso.inv.app ⊤
    (g.pullbackSections (Proj.twistingSheaf B (e : ℤ)) ⊤
      (Proj.toTwistingSheaf B (rfl : (e : ℤ) = e) ⊤ (s j))))
  have hSec (j : τ) :
      iso.hom.app ⊤ (I.subschemeι.pullbackSections (Proj.twistingSheaf A (d : ℤ)) ⊤
        (Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤ (p j))) =
        g.pullbackSections (Proj.twistingSheaf B (e : ℤ)) ⊤
          (Proj.toTwistingSheaf B (rfl : (e : ℤ) = e) ⊤ (s j)) := by
    have h := congrArg (fun t ↦ iso.hom.app ⊤ t) (hp j)
    exact h.trans (ConcreteCategory.congr_hom (congrArg (fun z ↦ Hom.app z ⊤) iso.inv_hom_id) _)
  exact ⟨p, hSec, fun L _ _ q a ha b hb hA hB hNZ ↦
    exists_eval_eq_smul_of_twistIso I.subschemeι g p s iso hSec q a ha b hb hA hB hNZ⟩

/-- The degree-m homogeneous forms giving the tensor-power coordinates of a vector. -/
def projectivePowerForm (m : ℕ) (j : Fin m → μ) : B m :=
  ⟨∏ l, (X (j l) : MvPolynomial μ k), (mem_homogeneousSubmodule _ _).mpr (by
    simpa using IsHomogeneous.prod Finset.univ (fun l ↦ (X (j l) : MvPolynomial μ k))
      (fun _ ↦ 1) (fun l _ ↦ isHomogeneous_X k (j l)))⟩

theorem aeval_projectivePowerForm (m : ℕ) (b : μ → L) (j : Fin m → μ) :
    aeval b (projectivePowerForm (k := k) m j).val = projectivePowerCoordinates m b j := by
  simp [projectivePowerForm, projectivePowerCoordinates]

private instance polynomialTwistInvertible {J : Type u} (n : ℤ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (homogeneousSubmodule J k)) (Proj.twistingSheaf (homogeneousSubmodule J k) n) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top X
    (fun i ↦ (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i))
    (Proj.iSup_basicOpen_eq_top (homogeneousSubmodule J k) (X : J → MvPolynomial J k)
      (irrelevant_eq_span_X J k).le) n

/-- A twist isomorphism for the target power gives ambient equations whose evaluated tuple
represents the tensor power of every target point. -/
theorem exists_projectivePowerForms_of_pulledBackTwistIso
    (I : (Proj A).IdealSheafData) (g : I.subscheme ⟶ Proj B)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hLift : Function.Surjective
      (I.subschemeι.pullbackSections (Proj.twistingSheaf A (d : ℤ)) ⊤ ∘
        (Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤)))
    (iso : (pullback I.subschemeι).obj (Proj.twistingSheaf A (d : ℤ)) ≅
      (pullback g).obj (Proj.twistingSheaf B (m : ℤ))) :
    ∃ p : (Fin m → μ) → A d,
      (∀ (L : Type u) [Field L] [Algebra k L] (a : ι → L), a ∈ MvPolynomial.zeroLocus L
          (ProjectiveSpectrum.vanishingIdeal (Set.range I.subschemeι)).toIdeal →
        (∀ j, aeval a (p j).val = 0) → a = 0) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (q : Spec (.of L) ⟶ I.subscheme)
      (a : ι → L) (ha : a ≠ 0) (b : μ → L) (hb : b ≠ 0),
      q ≫ I.subschemeι = polynomialProjectivePointOver (k := k) a ha →
      q ≫ g = polynomialProjectivePointOver (k := k) b hb →
      ∃ c : L, c ≠ 0 ∧ (fun j ↦ MvPolynomial.aeval a (p j).val) =
        c • projectivePowerCoordinates m b := by
  obtain ⟨p, hSections, hp⟩ := exists_projectiveForms_of_pulledBackTwistIso I g hLift iso
    (projectivePowerForm (k := k) m)
  refine ⟨p, ?_, fun L _ _ q a ha b hb hA hB ↦ ?_⟩
  · intro L _ _ a ha hZero
    apply noBasepoint_polynomial_vanishingIdeal_of_restricted_nonvanishingLocus
      I.subschemeι hd p _ a ha hZero
    intro y
    have hTop := Proj.iSup_basicOpen_eq_top B (X : μ → MvPolynomial μ k)
      (irrelevant_eq_span_X μ k).le
    have hx (i : μ) : (X i : MvPolynomial μ k) ∈ B 1 :=
      (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X k i)
    obtain ⟨z, hz⟩ := Opens.mem_iSup.mp (hTop.ge (Opens.mem_top (g y)))
    let j : Fin m → μ := fun _ ↦ z
    use j
    let s := Proj.toTwistingSheaf B (rfl : (m : ℤ) = m) ⊤ (projectivePowerForm (k := k) m j)
    let u := g.pullbackSections (Proj.twistingSheaf B (m : ℤ)) ⊤ s
    have hMem : y ∈ ((pullback g).obj (Proj.twistingSheaf B (m : ℤ))).nonvanishingLocus u := by
      unfold u s
      rw [Scheme.Hom.nonvanishingLocus_pullbackSections, Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf X hx hTop]
      change g y ∈ Proj.basicOpen B ((projectivePowerForm (k := k) m j).val)
      have hPow : (projectivePowerForm (k := k) m j).val = (X z : MvPolynomial μ k) ^ m := by
        simp [projectivePowerForm, j]
      rw [hPow, Proj.basicOpen_pow _ _ _ hm]
      exact hz
    let r : Γ((pullback I.subschemeι).obj (Proj.twistingSheaf A (d : ℤ)), ⊤) :=
      I.subschemeι.pullbackSections (Proj.twistingSheaf A (d : ℤ)) ⊤
        (Proj.toTwistingSheaf A (rfl : (d : ℤ) = d) ⊤ (p j))
    have hu : iso.hom.app ⊤ r = u := hSections j
    have hIsoMem : y ∈ ((pullback g).obj (Proj.twistingSheaf B (m : ℤ))).nonvanishingLocus
        (iso.hom.app ⊤ r) := hu.symm ▸ hMem
    exact (nonvanishingLocus_hom_app iso r) ▸ hIsoMem
  · have hNZ : ∃ j, aeval b (projectivePowerForm (k := k) m j).val ≠ 0 := by
      obtain ⟨z, hz⟩ := Function.ne_iff.mp hb
      refine ⟨fun _ ↦ z, ?_⟩
      rw [aeval_projectivePowerForm]
      simpa [projectivePowerCoordinates] using pow_ne_zero m (show b z ≠ 0 from hz)
    obtain ⟨c, hc, he⟩ := hp L q a ha b hb hA hB hNZ
    refine ⟨c, hc, ?_⟩
    simpa only [aeval_projectivePowerForm] using he

#print axioms exists_projectivePowerForms_of_pulledBackTwistIso

#print axioms exists_projectiveForms_of_pulledBackTwistIso

end
end GonalityDensity
