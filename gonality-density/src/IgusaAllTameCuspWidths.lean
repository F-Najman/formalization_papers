import IgusaModularJCusps
import IgusaTameCuspUnipotent

/-! # The number and widths of the poles of j at every fine tame level -/
open TauCeti IgusaGonality IgusaMarkedTower IgusaTameCuspInertia IgusaModularDegree
namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N] [Fact p.Prime] [CharP K p]

/-- Every marked component at tame level N ≥ 3 has DΓ(N)/N places over j = ∞.
At each such place the elliptic j-invariant has pole order exactly N. -/
theorem tameJ_cusp_count_and_width (T : Mark K p N) :
    {P : Place K T.base.functionField | P.ord (tameJ T) < 0}.ncard = principalIndex N / N ∧
    ∀ P : Place K T.base.functionField, P.ord (tameJ T) < 0 → P.ord (tameJ T) = -(N : ℤ) := by
  by_cases h3 : N = 3
  · subst N
    simpa only [IgusaLevelThreeBinary.principalIndex_three, Nat.reduceDiv, Nat.cast_ofNat] using tameJ_cusps_three T
  have hf := T.fine
  let : NeZero (N : K) := ⟨T.tame⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let ζ := hz.toRootsOfUnity
  have hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N := by
    change IsPrimitiveRoot (((hz.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hz.val_toRootsOfUnity_coe]
  let x := cuspMarkPoint K N ζ hζ T.tame
  obtain ⟨S,hS⟩ := exists_mark_on_component (p := p) T.tame hf x
  have hx : cuspMarkPoint K N ζ hζ S.tame ∈ connectedComponent S.point := by
    rw [hS]; exact mem_connectedComponent
  obtain ⟨P,g,hP,hd,hg,hfix⟩ := IgusaTameCusp.exists_tate_branch_inertia S ζ hζ hx
  have hw := (tameJ_cusp_count_of_inertia S P hP hd g hg hfix).2 P hP
  exact tameJ_cusp_count_of_component_pole T (by omega) S P hw

#print axioms tameJ_cusp_count_and_width
end
end IgusaAllTame
