import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Noetherian.Basic

/-! # Exact specialization of finite module presentations -/

namespace GonalityDensity

open TensorProduct Finset LinearMap
open scoped TensorProduct

variable {R : Type*} [CommRing R] [IsNoetherianRing R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A finite surjection has a single finite list of relations giving its
kernel after every scalar extension. Specialization need not be flat. -/
theorem exists_relations_for_every_scalar_extension
    (f : (ι → R) →ₗ[R] M) (hf : Function.Surjective f) :
    ∃ T : Finset (ι → R), ∀ {S : Type*} [CommRing S] [Algebra R S],
      ∀ y : ι → S,
        f.baseChange S ((TensorProduct.piScalarRight R S S ι).symm y) = 0 ↔
          y ∈ Submodule.span S (Set.range
            (fun v : T ↦ fun i ↦ algebraMap R S (v.val i))) := by
  classical
  obtain ⟨A,hA,hSpan⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian f.ker)
  let T := hA.toFinset
  have hT : Submodule.span R (↑T : Set (ι → R)) = f.ker := by
    rw [Set.Finite.coe_toFinset, hSpan]
  refine ⟨T,?_⟩
  intro S _ _ y
  let g := Fintype.linearCombination R (fun t : T ↦ t.val)
  have hRange : Set.range (fun t : T ↦ t.val) = (↑T : Set (ι → R)) := by
    ext x
    exact ⟨fun ⟨t,ht⟩ ↦ ht ▸ t.property, fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩
  have hg : g.range = f.ker := (Fintype.range_linearCombination _ _).trans
    ((congrArg (Submodule.span R) hRange).trans hT)
  have he : Function.Exact (g.baseChange S) (f.baseChange S) := by
    change Function.Exact (LinearMap.lTensor S g) (LinearMap.lTensor S f)
    exact lTensor_exact S (LinearMap.exact_iff.mpr hg.symm) hf
  let e := TensorProduct.piScalarRight R S S ι
  let v (t : T) : ι → S := fun i ↦ algebraMap R S (t.val i)
  let W := Submodule.span S (Set.range v)
  have hrel (t : T) : f t.val = 0 := LinearMap.mem_ker.mp (hT ▸ Submodule.subset_span t.property)
  have hmap (z : S ⊗[R] (T → R)) : e (g.baseChange S z) ∈ W := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add,map_add]
      exact W.add_mem h₁ h₂
    | tmul s z =>
      rw [LinearMap.baseChange_tmul]
      have h : e (s ⊗ₜ[R] g z) =
          ∑ t : T, (algebraMap R S (z t) * s) • v t := by
        ext i
        simp only [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
        rw [show g z = ∑ t : T, z t • t.val from Fintype.linearCombination_apply _ _ _]
        rw [Algebra.smul_def]
        change algebraMap R S ((∑ t : T, z t • t.val) i) * s =
          (∑ t : T, (algebraMap R S (z t) * s) • v t) i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [v]
        ring
      rw [h]
      exact W.sum_mem fun t _ ↦ W.smul_mem _ (Submodule.subset_span (Set.mem_range_self t))
  change f.baseChange S (e.symm y) = 0 ↔ y ∈ W
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (he _).mp h
    simpa only [hz, e.apply_symm_apply] using hmap z
  · intro h
    refine Submodule.span_induction (p := fun y _ ↦ f.baseChange S (e.symm y) = 0)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨t,rfl⟩
      have hh : e ((1 : S) ⊗ₜ[R] t.val) = v t := by
        ext i
        simp [e,v,Algebra.smul_def]
      rw [← hh, e.symm_apply_apply, LinearMap.baseChange_tmul,hrel,tmul_zero]
    · simp
    · intro a b _ _ ha hb
      simp [map_add,ha,hb]
    · intro c a _ ha
      simp [map_smul,ha]

end GonalityDensity

#print axioms GonalityDensity.exists_relations_for_every_scalar_extension
