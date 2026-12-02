import IgusaPoonenBound

/-! # Passing uniform bounds through finite reductions of a representation -/

open AlgebraicGeometry TauCeti IgusaGonality IgusaAllTame
open scoped MatrixGroups

namespace IgusaPoonen

/-- A downward-directed family of finite-index subgroups with uniformly bounded
indices attains its intersection. -/
theorem exists_eq_iInf_of_directed_of_index_le {S ι : Type*} [Group S] [Nonempty ι]
    (U : ι → Subgroup S) (hU : Directed (· ≥ ·) U) (hf : ∀ i, (U i).FiniteIndex)
    {B : ℕ} (hB : ∀ i, (U i).index ≤ B) :
    ∃ i, (⨅ j, U j) = U i := by
  classical
  let P (n : ℕ) := ∃ i, (U i).index = n
  let k := Classical.arbitrary ι
  obtain ⟨i, hi⟩ := Nat.findGreatest_spec (P := P) (hB k) (show P (U k).index from ⟨k, rfl⟩)
  have hmax (j : ι) : (U j).index ≤ (U i).index := by
    rw [hi]
    exact Nat.le_findGreatest (hB j) (show P (U j).index from ⟨j, rfl⟩)
  refine ⟨i, le_antisymm (iInf_le _ _) (le_iInf fun j => ?_)⟩
  obtain ⟨l, hli, hlj⟩ := hU i j
  have heq : U l = U i := by
    by_contra hne
    let : (U l).FiniteIndex := hf l
    exact (hmax l).not_gt (Subgroup.index_strictAnti (lt_of_le_of_ne hli hne))
  exact heq ▸ hlj

/-- Reductions whose kernels form a neighborhood basis separate a closed image
from every point outside it. -/
theorem range_eq_iInf_comap_range_of_isClosed {A S ι : Type*} [Group A] [Group S]
    [TopologicalSpace S] [IsTopologicalGroup S] (ρ : A →* S)
    {G : ι → Type*} [∀ i, Group (G i)] (red : ∀ i, S →* G i)
    (hclosed : IsClosed (ρ.range : Set S))
    (hker : ∀ U ∈ nhds (1 : S), ∃ i, ((red i).ker : Set S) ⊆ U) :
    ρ.range = ⨅ i, (((red i).comp ρ).range).comap (red i) := by
  apply le_antisymm
  · apply le_iInf
    intro i x hx
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, rfl⟩
  · intro x hx
    by_contra hn
    let U : Set S := (fun z : S => x * z) ⁻¹' (ρ.range : Set S)ᶜ
    have hU : U ∈ nhds (1 : S) := by
      apply (hclosed.isOpen_compl.preimage (continuous_const.mul continuous_id)).mem_nhds
      change x * 1 ∉ ρ.range
      simpa only [mul_one] using hn
    obtain ⟨i, hi⟩ := hker U hU
    obtain ⟨a, ha⟩ : x ∈ (((red i).comp ρ).range).comap (red i) :=
      iInf_le (fun i => (((red i).comp ρ).range).comap (red i)) i hx
    have hz : x⁻¹ * ρ a ∈ (red i).ker := by
      change red i (ρ a) = red i x at ha
      rw [MonoidHom.mem_ker, map_mul, map_inv, ha, inv_mul_cancel]
    have hout := hi hz
    change x * (x⁻¹ * ρ a) ∉ ρ.range at hout
    have hmem : ρ a ∈ ρ.range := ⟨a, rfl⟩
    exact hout (by simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hmem)

/-- If finite reductions detect the representation image, the finite-level
comparison with the proper modular quotients gives the finite-index bound
for the image itself. The maps `j` express the geometric comparison. -/
theorem representation_range_index_bound {k F A S ι : Type}
    [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Group A] [Group S] [Nonempty ι]
    {p : ℕ} [Fact p.Prime] [CharP k p] (ρ : A →* S)
    (e N : ι → ℕ) (red : ∀ i, S →* LevelGroup p (e i) (N i))
    (hred : ∀ i, Function.Surjective (red i)) (hN : ∀ i, 0 < N i) (ht : ∀ i, ¬ p ∣ N i)
    (hdir : Directed (· ≥ ·) fun i => (((red i).comp ρ).range).comap (red i))
    (hsep : ρ.range = ⨅ i, (((red i).comp ρ).range).comap (red i))
    (hF : IsFunctionField k F) {d : ℕ} (hd : gonality k F ≤ d)
    (j : ∀ i, (modularQuotient k p (N i) (hN i) (ht i) (e i)
      (signEnlargement ((red i).comp ρ).range)).toScheme.functionField →ₐ[k] F) :
    ρ.range.FiniteIndex ∧ ρ.range.index ≤ (24 * (p^2 + 1) * d) / (p - 1) := by
  let U (i : ι) := (((red i).comp ρ).range).comap (red i)
  have hf (i : ι) : (U i).FiniteIndex := by
    let : NeZero (N i) := ⟨(hN i).ne'⟩
    let : NeZero (p^(e i)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    dsimp only [U]
    infer_instance
  have hb (i : ι) : (U i).index ≤ (24 * (p^2 + 1) * d) / (p - 1) := by
    dsimp only [U]
    rw [Subgroup.index_comap_of_surjective _ (hred i)]
    exact image_index_bound (hN i) (ht i) ((red i).comp ρ) hF hd (j i)
  obtain ⟨i, hi⟩ := exists_eq_iInf_of_directed_of_index_le U hdir hf hb
  rw [hsep, show (⨅ i, (((red i).comp ρ).range).comap (red i)) = ⨅ i, U i from rfl, hi]
  exact ⟨hf i, hb i⟩

#print axioms exists_eq_iInf_of_directed_of_index_le
#print axioms range_eq_iInf_comap_range_of_isClosed
#print axioms representation_range_index_bound

end IgusaPoonen
