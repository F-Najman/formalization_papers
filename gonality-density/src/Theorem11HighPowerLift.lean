import Theorem11SectionLift
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-! # Lifting sections of high powers from the special fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti TauCeti.AlgebraicGeometry Scheme.Modules
open Module (finrank)

namespace Theorem11

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "g" => (X ↘ Spec (CommRingCat.of R))
local notation "k" => IsLocalRing.ResidueField R
local notation "C" => Over.left (specialFiber R g)
local notation "j" => specialFiberι R g

set_option backward.isDefEq.respectTransparency false in
/-- If a line bundle has positive special-fibre degree, all sufficiently high tensor
powers have surjective restriction of global sections, provided their first cohomology
on the model is finite. -/
theorem exists_bound_surjective_pullbackSections_specialFiberι
    [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyIntegral g]
    (A : InvertibleSheaf X)
    (hfinite : ∀ n : ℕ, Module.Finite R (Cohomology (TauCeti.tensorPow A n).obj 1))
    (hpos : letI : Scheme.Over C (Spec (.of k)) := ⟨(specialFiber R g).hom⟩
      0 < LineBundleClass.eulerDegree k (LineBundleClass.pullback j (LineBundleClass.mk A))) :
    ∃ bound : ℕ, ∀ n > bound,
      Function.Surjective ((j).pullbackSections (TauCeti.tensorPow A n).obj ⊤) := by
  let c := (specialFiber R g).hom
  let : Scheme.Over C (Spec (.of k)) := ⟨c⟩
  let s := Spec.map (CommRingCat.ofHom (algebraMap R k))
  have : IsProper (C ↘ Spec (.of k)) := inferInstanceAs (IsProper (pullback.snd g s))
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd g s))
  have : GeometricallyIntegral (C ↘ Spec (.of k)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd g s))
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  let d := LineBundleClass.eulerDegree k (LineBundleClass.pullback j (LineBundleClass.mk A))
  have hd : 0 < d := hpos
  let gen := finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1)
  refine ⟨2 * gen, fun n hn => ?_⟩
  let P := TauCeti.tensorPow A n
  let L := (InvertibleSheaf.pullback j).obj P
  have hdeg : L.eulerDegree k = n * d := by
    dsimp only [L, P, d]
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow,
      LineBundleClass.eulerDegree_pow_of_isIntegral]
  have hlarge : 2 * (gen : ℤ) - 2 < L.eulerDegree k := by
    have hmul : (n : ℤ) ≤ n * d :=
      le_mul_of_one_le_right (Int.natCast_nonneg n) (by omega)
    rw [hdeg]
    omega
  have hv := InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
    L hlarge
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj P
  have : Module.Finite R (Cohomology E.obj 1) := hfinite n
  exact surjective_pullbackSections_specialFiberι R E (by
    change Subsingleton (Cohomology ((Scheme.Modules.pullback j).obj P.obj) 1)
    exact hv)

#print axioms exists_bound_surjective_pullbackSections_specialFiberι

end Theorem11
