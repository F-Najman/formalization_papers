import Theorem13bCoarse
import Theorem12CongruenceIndexGeometric
import IgusaTameCuspInertia
import IgusaTameCuspComponents
import IgusaTameConnectedYOne

/-! # Irreducibility of the geometric coarse modular quotient -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open IgusaTameComponents IgusaFullLevelUniversal IgusaPrincipalMass IgusaTameCuspInertia IgusaTameAction
open NajmanSupersingular.YOneModel
open scoped MatrixGroups
namespace Theorem13
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {K : Type} [Field K] [IsAlgClosed K] {N : ℕ} [NeZero N] (hn : (N : K) ≠ 0)
  (hl : 4 ≤ N) (G : Subgroup (GL (Fin 2) (ZMod N))) (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
private abbrev h3 := (by decide : 3 ≤ 4).trans hl
local notation "Y" => fullLevelScheme K N
include hd in
/-- Surjectivity of the determinant makes the group transitive on connected
components whenever the one-point moduli curve is connected. -/
theorem fullDet_moves_into [ConnectedSpace (geometricCurve N K)] (x y : Y) :
    ∃ g : G, (schemeIso hn (h3 hl) g.val).hom x ∈ connectedComponent y := by
  classical
  have : NeZero (N : K) := ⟨hn⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let η := hw.toRootsOfUnity
  have hη : IsPrimitiveRoot ((η : Kˣ) : K) N := by
    change IsPrimitiveRoot (((hw.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hw.val_toRootsOfUnity_coe]
  let c := cuspMarkPoint K N η hη hn
  have hf := cuspMarkPoint_fixed_upper K N η hη hn (h3 hl)
  have hc := diagonalOrbit_of_unipotent_fixed hn hl c hf
  obtain ⟨d, hxy⟩ := diagonal_moves_into hn (h3 hl) hc x y
  have hmem : d ∈ G.map Matrix.GeneralLinearGroup.det := hd ▸ Subgroup.mem_top d
  obtain ⟨g, hg, he⟩ := hmem
  have hm : (secondDiagonal N d)⁻¹ * g ∈ Matrix.SpecialLinearGroup.toGL.range := by
    rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    simp [MonoidHom.mem_ker, he]
  obtain ⟨s, hs⟩ := hm
  let z := (diagIso hn (h3 hl) d).hom x
  have hz := stabilizesComponent_of_componentAction_eq_one hn (h3 hl) z
    (Theorem12.componentAction_eq_one_of_diagonalOrbit hn (h3 hl) c hc hf) s
  change _ ∈ (componentOpen K N hn (h3 hl) z : Set Y) at hz
  rw [componentOpen_coe] at hz
  have hz' : z ∈ connectedComponent y := hxy
  rw [← connectedComponent_eq hz'] at hz
  refine ⟨⟨g, hg⟩, ?_⟩
  have hprod : secondDiagonal N d * Matrix.SpecialLinearGroup.toGL s = g := by rw [hs, mul_inv_cancel_left]
  change (schemeIso hn (h3 hl) g).hom x ∈ connectedComponent y
  rw [← hprod, schemeIso_mul]
  exact hz

include hd in
/-- A surjective invariant map from the full-level curve is already surjective
on any one of its connected components. -/
theorem component_surjects [ConnectedSpace (geometricCurve N K)] {Z : Scheme}
    (j : Y ⟶ Z) [Surjective j] (hj : ∀ g : G, (schemeIso hn (h3 hl) g.val).hom ≫ j = j)
    (x : Y) : Surjective (componentInclusion K N hn (h3 hl) x ≫ j) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨v,rfl⟩ := j.surjective y
  obtain ⟨g,hg⟩ := fullDet_moves_into hn hl G hd v x
  rw [← componentOpen_coe K N hn (h3 hl) x] at hg
  refine ⟨⟨_,hg⟩, ?_⟩
  exact congrArg (fun m : Y ⟶ Z ↦ m v) (hj g)

end
end Theorem13
