import Theorem12ComplexQuotient

/-! Diagonal changes of basis identify the function fields of the complex components. -/

open AlgebraicGeometry CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry
open IgusaGonality IgusaPrincipalMass IgusaFullLevelUniversal IgusaTameAction
open IgusaTameComponents IgusaTameCuspInertia

namespace Theorem12
noncomputable section

variable {N : ℕ} [NeZero N] (h4 : 4 ≤ N) (x y : fullLevelScheme ℂ N)

private abbrev h3 := (by decide : 3 ≤ 4).trans h4
private theorem hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)

private theorem exists_complex_diagonalOrbit :
    ∃ c : fullLevelScheme ℂ N, DiagonalOrbit hN (h3 h4) c := by
  let : NeZero (N : ℂ) := ⟨hN⟩
  let : ConnectedSpace (NajmanSupersingular.YOneModel.geometricCurve N ℂ) :=
    NajmanSupersingular.YOneModel.geometricCurve_complex_connectedSpace N h4
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  let η := hζ.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : ℂˣ) : ℂ) N := by
    change IsPrimitiveRoot (((hζ.toRootsOfUnity : rootsOfUnity N ℂ) : ℂˣ) : ℂ) N
    rwa [hζ.val_toRootsOfUnity_coe]
  let c := cuspMarkPoint ℂ N η hη hN
  exact ⟨c, diagonalOrbit_of_unipotent_fixed hN h4 c
    (cuspMarkPoint_fixed_upper ℂ N η hη hN (h3 h4))⟩

private abbrev inclusion (z : fullLevelScheme ℂ N) := componentInclusion ℂ N hN (h3 h4) z

private theorem diagonal_range {d : (ZMod N)ˣ}
    (hd : (diagIso hN (h3 h4) d).hom x ∈ connectedComponent y) :
    Set.range (inclusion h4 x ≫ (diagIso hN (h3 h4) d).hom) =
      Set.range (inclusion h4 y) := by
  let e := diagIso hN (h3 h4) d
  change Set.range (e.hom ∘ inclusion h4 x) = Set.range (inclusion h4 y)
  rw [Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι, componentOpen_coe,
    componentOpen_coe]
  exact (e.hom.homeomorph.image_connectedComponent x).trans (connectedComponent_eq hd).symm

/-- Any two complex full-level components are isomorphic over `ℂ`. -/
theorem exists_complexComponentIso :
    ∃ e : complexPrincipalComponent h4 x ≅ complexPrincipalComponent h4 y,
      e.hom.IsOver (Spec (.of ℂ)) := by
  obtain ⟨c, hc⟩ := exists_complex_diagonalOrbit h4
  obtain ⟨d, hd⟩ := diagonal_moves_into hN (h3 h4) hc x y
  let e := diagIso hN (h3 h4) d
  let i := IsOpenImmersion.isoOfRangeEq (inclusion h4 x ≫ e.hom) (inclusion h4 y)
    (diagonal_range h4 x y hd)
  refine ⟨i, ⟨?_⟩⟩
  let m : fullLevelScheme ℂ N ⟶ Spec (.of ℂ) := (fullLevelSchemeOver ℂ N hN (h3 h4)).hom
  have hi : i.hom ≫ inclusion h4 y = inclusion h4 x ≫ e.hom :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he : e.hom ≫ m = m := schemeIso_over hN (h3 h4) _
  change i.hom ≫ inclusion h4 y ≫ m = inclusion h4 x ≫ m
  rw [← Category.assoc, hi, Category.assoc, he]

/-- Every complex full-level component has the same gonality. -/
theorem complexPrincipalComponent_gonality_eq :
    gonality ℂ (complexPrincipalComponent h4 x).functionField =
      gonality ℂ (complexPrincipalComponent h4 y).functionField := by
  obtain ⟨e, he⟩ := exists_complexComponentIso h4 x y
  let _ := he
  let E := AlgEquiv.ofRingEquiv (f := e.hom.functionFieldEquiv)
    (e.hom.functionFieldMap_algebraMap ℂ)
  exact E.gonality_eq.symm

#print axioms exists_complexComponentIso
#print axioms complexPrincipalComponent_gonality_eq

end
end Theorem12
