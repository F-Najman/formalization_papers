import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # Global sections that give generators of the affine chart rings of an ample embedding

This is the commutative-ring version of the construction in `DensityCubeAmpleEmbeddingCoordinates`.
Its coordinate charts and structure morphisms use the specified affine base.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Theorem11.AffineBase

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A finite system of global sections of one line bundle has selected affine nonvanishing
charts. On each selected chart the normalized coordinates generate its ring over the base ring. -/
structure ProjectiveSectionCoordinates where
  line : InvertibleSheaf X
  coords : Type u
  finite : Finite coords
  sectionAt : coords → Γ(line.obj, ⊤)
  chartIndex : Type u
  main : chartIndex → coords
  openAt : chartIndex → X.Opens
  covers : ⨆ i, openAt i = ⊤
  affine : ∀ i, IsAffineOpen (openAt i)
  nonvanishing : ∀ i,
    openAt i = line.obj.nonvanishingLocus (sectionAt (main i))
  generates : ∀ i, letI := f.sectionsAlgebra (openAt i)
    ∃ T : Finset Γ(X, openAt i), Algebra.adjoin k (T : Set Γ(X, openAt i)) = ⊤ ∧
      ∀ r ∈ T, ∃ j : coords,
        line.obj.presheaf.map (openAt i).leTop.op (sectionAt j) =
          r • line.obj.presheaf.map (openAt i).leTop.op (sectionAt (main i))

private theorem finiteType_sectionsAlgebra [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    Algebra.FiniteType k Γ(X, U) := by
  let := f.sectionsAlgebra U
  rw [← RingHom.finiteType_algebraMap, f.algebraMap_sections]
  have hp := f.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU
    (show U ≤ f ⁻¹ᵁ ⊤ by simp)
  exact hp.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

variable {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]

private theorem eventually_exists_scalar_extension
    [CompactSpace X] [QuasiSeparatedSpace X] (s : Γ(M, ⊤))
    (r : Γ(X, M.nonvanishingLocus s)) :
    ∀ᶠ n in Filter.atTop, ∃ t : Γ(TauCeti.tensorPow M n, ⊤),
      (TauCeti.tensorPow M n).presheaf.map (M.nonvanishingLocus s).leTop.op t =
        r • (TauCeti.tensorPow M n).presheaf.map (M.nonvanishingLocus s).leTop.op
          (tensorPowSection s n) := by
  have h := eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules)
    (U := (⊤ : X.Opens)) (by simpa using isCompact_univ)
    (by simpa using (isQuasiSeparated_univ : IsQuasiSeparated (Set.univ : Set X))) s r
  filter_upwards [h] with n hn
  obtain ⟨t, ht⟩ := hn
  let e := (λ_ (TauCeti.tensorPow M n)).hom
  refine ⟨e.app ⊤ t, ?_⟩
  refine (Scheme.Modules.Hom.naturality_apply e (M.nonvanishingLocus s).leTop t).symm.trans ?_
  have h₀ : (𝟙_ X.Modules ⊗ TauCeti.tensorPow M n).presheaf.map
      (M.nonvanishingLocus s).leTop.op t = _ := ht
  rw [h₀]
  exact (leftUnitor_hom_app_tmulRight r _).trans
    (congrArg (r • ·) (map_tensorPowSection (M.nonvanishingLocus s).leTop s n).symm)

set_option maxHeartbeats 5000000 in
/-- An ample class on a finite-type scheme over a commutative ring provides a finite system of one
degree with affine charts and normalized coordinates generating each chart ring. -/
theorem nonempty_projectiveSectionCoordinates_of_isAmple
    [LocallyOfFiniteType f] [CompactSpace X] [QuasiSeparatedSpace X]
    (A : InvertibleSheaf X) (hA : (LineBundleClass.mk A).IsAmple) :
    Nonempty (ProjectiveSectionCoordinates f) := by
  classical
  obtain ⟨D, -, hD⟩ := A.exists_common_power_nonvanishing_cover hA
  let M : X.Modules := TauCeti.tensorPow A.obj D
  let mInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := by
    unfold M
    infer_instance
  let W (t : Γ(M, ⊤)) : X.Opens := @Scheme.Modules.nonvanishingLocus X M mInv ⊤ t
  have hM (x : X) : ∃ t : Γ(M, ⊤), x ∈ W t ∧ IsAffineOpen (W t) := hD x
  choose s hx ha using hM
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (W (s x) : Set X))
    (fun x ↦ (W (s x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let U (i : I) := W (s i)
  have hcover : ⨆ i : I, U i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hxi⟩
  have hGen (i : I) : letI := f.sectionsAlgebra (U i)
      ∃ T : Finset Γ(X, U i), Algebra.adjoin k (T : Set Γ(X, U i)) = ⊤ :=
    (finiteType_sectionsAlgebra f (ha i)).out
  choose T hT using hGen
  let Z := Σ i : I, ↥(T i)
  have hAll : ∀ᶠ n in Filter.atTop, ∀ z : Z, ∃ t : Γ(TauCeti.tensorPow M n, ⊤),
      (TauCeti.tensorPow M n).presheaf.map (U z.1).leTop.op t =
        z.2.1 • (TauCeti.tensorPow M n).presheaf.map (U z.1).leTop.op
          (tensorPowSection (s z.1) n) := by
    rw [Filter.eventually_all]
    exact fun z ↦ @eventually_exists_scalar_extension X M mInv _ _ (s z.1) z.2.1
  obtain ⟨n, hall⟩ := Filter.eventually_atTop.mp hAll
  let N := n + 1
  have hN : 0 < N := Nat.zero_lt_succ n
  choose r hr using hall N (Nat.le_succ n)
  let L : InvertibleSheaf X := ⟨TauCeti.tensorPow M N,
    @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorPow X M mInv N⟩
  let t (i : I) : Γ(L.obj, ⊤) := tensorPowSection (s i) N
  let v (z : Z) : Γ(L.obj, ⊤) := r z
  refine ⟨{
    line := L
    coords := I ⊕ Z
    finite := inferInstance
    sectionAt := Sum.elim t v
    chartIndex := I
    main := Sum.inl
    openAt := U
    covers := hcover
    affine := fun i ↦ ha i
    nonvanishing := ?_
    generates := ?_ }⟩
  · intro i
    exact (@Scheme.Modules.nonvanishingLocus_tensorPowSection X M mInv ⊤ (s i) N hN).symm
  · intro i
    exact ⟨T i, hT i, fun a ha ↦ ⟨Sum.inr ⟨i, ⟨a, ha⟩⟩, hr ⟨i, ⟨a, ha⟩⟩⟩⟩

#print axioms nonempty_projectiveSectionCoordinates_of_isAmple

end
end Theorem11.AffineBase
