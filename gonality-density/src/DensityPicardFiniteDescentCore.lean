import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Stable quasi-affine opens for finite descent

For a finite base cover, each orbit of the descent relation is finite.
If the orbit fits in an affine open, its saturated interior is open,
stable, and quasi-affine. The argument uses the descent relation itself
and does not require a Galois group on the model.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme

namespace GonalityDensity

noncomputable section

universe u

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'} (D : DescentDatum p X)

local notation "P" => (Limits.pullback p (Over.hom X ≫ p) : Scheme)
local notation "s" => pullback.snd p (Over.hom X ≫ p)
local notation "r" => pullback.fst p (Over.hom X ≫ p)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem exists_comp_descentRelation (z w : ↥P) (h : s w = D.act z) :
    ∃ v : ↥P, s v = s z ∧ D.act v = D.act w := by
  let A := pullback s D.act
  let a := pullback.fst s D.act
  let b := pullback.snd s D.act
  have hh : (a ≫ r) ≫ p = b ≫ r ≫ p := by
    rw [Category.assoc, pullback.condition (f := p), ← Category.assoc,
      pullback.condition (f := s), Category.assoc, D.act_hom_assoc]
    exact congrArg (fun m ↦ b ≫ m) (pullback.condition (f := p) (g := X.hom ≫ p))
  let B := pullback p (r ≫ p)
  let g : A ⟶ B := pullback.lift (a ≫ r) b hh
  let c : B ⟶ P := pullback.lift (pullback.fst p (r ≫ p))
    (pullback.snd p (r ≫ p) ≫ D.act)
    (by rw [Category.assoc, D.act_hom_assoc]; exact pullback.condition)
  let d : B ⟶ P := pullback.lift (pullback.fst p (r ≫ p))
    (pullback.snd p (r ≫ p) ≫ s)
    (by rw [Category.assoc, ← pullback.condition (f := p) (g := X.hom ≫ p)]; exact pullback.condition)
  have hcd : c ≫ D.act = d ≫ D.act := D.act_assoc
  have hc : g ≫ c = a := by
    apply pullback.hom_ext
    · simp [c, g]
    · simpa [c, g] using (pullback.condition (f := s) (g := D.act)).symm
  have hd : (g ≫ d) ≫ s = b ≫ s := by simp [d, g]
  have hact : (g ≫ d) ≫ D.act = a ≫ D.act := by
    rw [Category.assoc, ← hcd, ← Category.assoc, hc]
  obtain ⟨y, hyw, hyz⟩ := Scheme.Pullback.exists_preimage_pullback w z h
  refine ⟨(g ≫ d) y, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hd, Scheme.Hom.comp_apply, hyz]
  · rw [← Scheme.Hom.comp_apply, hact, Scheme.Hom.comp_apply, hyw]

variable [IsFinite p]

/-- For a finite cover, the points whose entire orbit lies in an open
form a stable open contained in it. -/
def descentStableCore (U : X.left.Opens) : X.left.Opens :=
  ⟨(s '' (D.act ⁻¹' (U : Set X.left)ᶜ))ᶜ,
    ((s).isClosedMap _ (U.isOpen.isClosed_compl.preimage D.act.continuous)).isOpen_compl⟩

theorem mem_descentStableCore_iff (U : X.left.Opens) (x : X.left) :
    x ∈ descentStableCore D U ↔ ∀ z : ↥P, s z = x → D.act z ∈ U := by
  constructor
  · intro hx z hz
    by_contra hn
    exact hx ⟨z, hn, hz⟩
  · intro hx hn
    obtain ⟨z, hz, he⟩ := hn
    exact hz (hx z he)

theorem descentStableCore_le (U : X.left.Opens) : descentStableCore D U ≤ U := by
  intro x hx
  let z := (pullback.lift X.hom (𝟙 X.left) (by simp) : X.left ⟶ P) x
  have hs : s z = x := by
    change (pullback.lift X.hom (𝟙 X.left) _ ≫ s) x = x
    simp
  have hD : D.act z = x := by
    change (pullback.lift X.hom (𝟙 X.left) _ ≫ D.act) x = x
    rw [D.lift_act]; rfl
  exact hD ▸ (mem_descentStableCore_iff D U x).mp hx z hs

theorem descentStableCore_isStable (U : X.left.Opens) : D.IsStable (descentStableCore D U) := by
  apply DescentDatum.isStable_of_forall_mem
  intro z hz
  apply (mem_descentStableCore_iff D U _).mpr
  intro w hw
  obtain ⟨v, hv, hv'⟩ := exists_comp_descentRelation D z w hw
  exact hv' ▸ (mem_descentStableCore_iff D U _).mp hz v hv

set_option backward.isDefEq.respectTransparency false in
/-- If any finite point set of the upstairs model fits in one affine open,
there are invariant quasi-affine opens through all its points. -/
theorem exists_stableQuasiAffineCover_of_finite_points
    [NoetherianSpace X.left]
    (hAff : ∀ A : Set X.left, A.Finite → ∃ U : X.left.Opens,
      U.toScheme.IsQuasiAffine ∧ A ⊆ (U : Set X.left)) :
    ∃ V : X.left → X.left.Opens,
      (∀ x, D.IsStable (V x)) ∧ (∀ x, (V x).toScheme.IsQuasiAffine) ∧ ∀ x, x ∈ V x := by
  classical
  have h (x : X.left) : ∃ V : X.left.Opens,
      D.IsStable V ∧ V.toScheme.IsQuasiAffine ∧ x ∈ V := by
    let O := D.act '' (s ⁻¹' ({x} : Set X.left))
    have hO : O.Finite := ((s).finite_preimage_singleton x).image D.act
    obtain ⟨U, hU, hcover⟩ := hAff O hO
    let V := descentStableCore D U
    have hUV : V ≤ U := descentStableCore_le D U
    have : CompactSpace V := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
    have hqa : V.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion (X.left.homOfLE hUV)
    refine ⟨V, descentStableCore_isStable D U, hqa, (mem_descentStableCore_iff D U _).mpr ?_⟩
    intro z hz
    exact hcover ⟨z, hz, rfl⟩
  choose V hV₁ hV₂ hV₃ using h
  exact ⟨V, hV₁, hV₂, hV₃⟩

#print axioms descentStableCore_le
#print axioms descentStableCore_isStable
#print axioms exists_stableQuasiAffineCover_of_finite_points

end
end GonalityDensity
