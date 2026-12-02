import Theorem12ArithmeticFullOpenSpecialization
import Theorem12GeometricReduction

/-! # The bound for an arithmetic open whose special fibre is open and closed in full level -/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry
open IgusaMarkedTower IgusaFullLevelUniversal IgusaPrincipalMass

namespace Theorem12
noncomputable section
open TheoremTwelve.ArithmeticFull

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme} (f : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 f]
local notation "η" => FractionRing R
local notation "κ" => Ideal.ResidueField (maximalIdeal R)
local notation "s" => Spec.algebraMap R κ

/-- Smoothness over a trait makes the generic fibre dense. Integrality of the generic fibre
therefore implies integrality of the total space. -/
theorem integral_of_integral_generic [IsIntegral (pullback f (Spec.algebraMap R η))] :
    IsIntegral X := by
  let i := genericFiberι R η f
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 _
  have hd : Dense (Set.range i) := by
    rw [show Set.range i = _ from range_genericFiberι R η f]
    exact (show Dense ({genericPoint (Spec (.of R))} : Set _) from
      dense_iff_closure_eq.mpr (genericPoint_spec _)).preimage f.isOpenMap
  have : IsIntegral (genericFiber R η f).left := ‹IsIntegral (pullback f (Spec.algebraMap R η))›
  have hi : IsIrreducible (Set.range i) := by
    simpa using (IrreducibleSpace.isIrreducible_univ _).image i i.continuous.continuousOn
  have hconn := hi.closure.isConnected
  rw [hd.closure_eq] at hconn
  have : ConnectedSpace X := connectedSpace_iff_univ.mpr hconn
  have : IsRegular X := IsRegular.of_smooth f
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk _

variable {p N : ℕ} [Fact p.Prime] [NeZero N] [IsAlgClosed (ResidueField R)]
  [IsAlgClosed (Ideal.ResidueField (maximalIdeal R))] [CharP (Ideal.ResidueField (maximalIdeal R)) p] [IsAffine X]
  [IsIntegral (pullback f (Spec.algebraMap R (FractionRing R)))]

/-- It suffices that a nonempty special fibre be an open-and-closed part of the full-level
modular scheme: each of its components contains the required supersingular marking. -/
theorem principal_bound_of_clopen_special (h4 : 4 ≤ N) (hn : (N : κ) ≠ 0)
    (j : pullback f s ⟶ fullLevelScheme κ N) [IsOpenImmersion j] [IsClosedImmersion j]
    (hj : j ≫ (fullLevelSchemeOver κ N hn (by omega)).hom = pullback.snd f s)
    (z : ↥(pullback f s : Scheme)) :
    letI : Scheme.Over (pullback f (Spec.algebraMap R η)) (Spec (.of η)) := ⟨pullback.snd _ _⟩
    (p-1) * modularIndex (CongruenceSubgroup.Gamma N) ≤
      12*(p^2+1)*gonality η (pullback f (Spec.algebraMap R η)).functionField := by
  let _ := integral_of_integral_generic f
  obtain ⟨T,hT⟩ := IgusaAllTame.exists_mark_on_component (p := p) hn (by omega) (j z)
  have hc : IsClopen (Set.range j) := ⟨j.isClosedMap.isClosed_range, j.isOpenMap.isOpen_range⟩
  have hr : Set.range T.inclusion ⊆ Set.range j := by
    rw [IgusaMarkedTower.Mark.inclusion, IgusaFullLevelUniversal.componentInclusion,
      Scheme.Opens.range_ι, componentOpen_coe, hT]
    exact hc.connectedComponent_subset ⟨z,rfl⟩
  let a := IsOpenImmersion.lift j T.inclusion hr
  have ha : a ≫ j = T.inclusion := IsOpenImmersion.lift_fac .. 
  have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift j T.inclusion hr))
  have hg := smoothAffine_generic_gonality_ge f a (by
    change a ≫ pullback.snd f s = T.baseMap
    rw [← hj]
    let m := (fullLevelSchemeOver κ N hn (by omega : 3 ≤ N)).hom
    exact (Category.assoc a j m).symm.trans (congrArg (· ≫ m) ha)) T.base_oneVariable
  exact (principal_geometric_gonality T).trans (Nat.mul_le_mul_left _ hg)

#print axioms integral_of_integral_generic
#print axioms principal_bound_of_clopen_special
end
end Theorem12
