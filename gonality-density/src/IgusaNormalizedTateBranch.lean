import IgusaAllTameCuspWidths

/-! # A normalized Tate valuation for computing the gonality of any tame component -/

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open IgusaTameCuspInertia IgusaTameCusp IgusaMarkedTower IgusaModularDegree IgusaGonality
namespace IgusaAllTame
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K] {N p : ℕ} [NeZero N]
    [Fact p.Prime] [CharP K p]
local instance : Field (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instField K ⟨N, NeZero.pos N⟩
local instance : Algebra K (CuspLevel K N) :=
  TauCeti.LaurentSeries.Level.instAlgebra K ⟨N, NeZero.pos N⟩

/-- On the component carrying a Tate marking the Laurent order is already normalized
on the modular function field. The distinguished place is fixed by the upper transvection. -/
theorem exists_normalized_tate_place (S : Mark K p N)
    (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N)
    (hc : cuspMarkPoint K N ζ hζ S.tame ∈ connectedComponent S.point) :
    ∃ (φ : S.base.functionField →ₐ[K] CuspLevel K N) (P : Place K S.base.functionField),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ S.base.fromSpecStalk (genericPoint S.base) ≫
        S.inclusion = classifying ζ hζ S.tame ∧
      (∀ x, (levelValuation K N).ord (φ x) = P.ord x) ∧ P.ord (tameJ S) < 0 ∧
      P.map (S.tameFieldAction (Theorem12.tameComponent_stable S)
        (unipotentElement (1 : ZMod N))) = P := by
  obtain ⟨φ,P,e,hφ,he,hord,hj,-⟩ := exists_tate_branch_place ζ hζ hc
  obtain ⟨ψ,hψ,hJ⟩ := exists_tate_branch_embedding ζ hζ hc
  have heq : φ = ψ := by
    have H := (cancel_mono (S.base.fromSpecStalk (genericPoint S.base) ≫ S.inclusion)).mp
      (hφ.trans hψ.symm)
    exact AlgHom.ext (fun x => congrArg (fun (t : CommRingCat.of S.base.functionField ⟶
      CommRingCat.of (CuspLevel K N)) => t x) (Spec.map_injective H))
  rw [← heq] at hJ
  have hjv := (tameJ_cusp_count_and_width S).2 P hj
  have H := hord (tameJ S)
  rw [hJ, ord_tate_j, hjv] at H
  have hn : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have he₁ : (e : ℤ) = 1 := by
    apply mul_right_cancel₀ (neg_ne_zero.mpr hn.ne')
    simpa only [one_mul] using H.symm
  exact ⟨φ,P,hφ,fun x => by simpa only [he₁,one_mul] using hord x,hj,
    tate_branch_place_unipotent S ζ hζ φ hφ P he hord⟩

/-- A component containing a chosen Tate marking has the same geometric gonality
as any component at the same fine level. -/
theorem exists_tate_component_of_same_gonality (T : Mark K p N) (h4 : 4 ≤ N) :
    ∃ (S : Mark K p N) (ζ : rootsOfUnity N K) (hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N),
      cuspMarkPoint K N ζ hζ S.tame ∈ connectedComponent S.point ∧
      gonality K S.base.functionField = gonality K T.base.functionField := by
  let : NeZero (N : K) := ⟨T.tame⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K N
  let ζ := hz.toRootsOfUnity
  have hζ : IsPrimitiveRoot ((ζ : Kˣ) : K) N := by
    change IsPrimitiveRoot (((hz.toRootsOfUnity : rootsOfUnity N K) : Kˣ) : K) N
    rwa [hz.val_toRootsOfUnity_coe]
  obtain ⟨S,hS⟩ := exists_mark_on_component (p := p) T.tame T.fine (cuspMarkPoint K N ζ hζ T.tame)
  obtain ⟨c,hc⟩ := exists_diagonalOrbit (p := p) T.tame h4
  obtain ⟨d,hd⟩ := IgusaTameComponents.diagonal_moves_into T.tame T.fine hc T.point S.point
  exact ⟨S,ζ,hζ,by rw [hS]; exact mem_connectedComponent,
    (IgusaAuxiliaryCommon.tameChangeFieldEquiv T S _ hd).gonality_eq⟩

#print axioms exists_normalized_tate_place
#print axioms exists_tate_component_of_same_gonality
end
end IgusaAllTame
