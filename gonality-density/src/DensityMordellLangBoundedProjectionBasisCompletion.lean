import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Completing selected projection rows using coordinate rows -/

namespace GonalityDensity

/-- Independent integral projection rows can be completed using only existing
coordinate rows, without increasing the entry bound past one. -/
theorem exists_projection_basis_completion
    {k α γ : Type*} [Field k] [CharZero k] [Fintype α] [DecidableEq α]
    (M : γ → α → ℕ) {B : ℕ} (hB : 1 ≤ B)
    (hM : ∀ i j, M i j ≤ B)
    (hli : LinearIndependent k (fun i j => (M i j : k))) :
    ∃ (s : Set α) (b : Module.Basis (γ ⊕ s) k (α → k)),
      (∀ i : γ, b (.inl i) = fun j => (M i j : k)) ∧
      (∀ i : s, b (.inr i) = Pi.single i.val 1) ∧
      ∀ i j, ∃ t : ℕ, t ≤ B ∧ b i j = (t : k) := by
  classical
  let v : γ ⊕ α → α → k :=
    Sum.elim (fun i j => (M i j : k)) (fun j => Pi.single j 1)
  let S : Set (γ ⊕ α) := Set.range Sum.inl
  have hS : LinearIndepOn k v S := by
    let e : γ ≃ S := Equiv.ofInjective Sum.inl Sum.inl_injective
    have hcomp : (fun i : S => v i.val) ∘ e = (fun i j => (M i j : k)) := rfl
    change LinearIndependent k (fun i : S => v i.val)
    exact (linearIndependent_equiv e).mp (hcomp.symm ▸ hli)
  let he : S ⊆ Set.univ := Set.subset_univ _
  let T := hS.extend he
  let s : Set α := Sum.inr ⁻¹' T
  have hs : ∀ i : γ, Sum.inl i ∈ T := fun i =>
    hS.subset_extend he (Set.mem_range_self i)
  let f : γ ⊕ s → T := Sum.elim
    (fun i => ⟨Sum.inl i, hs i⟩) (fun i => ⟨Sum.inr i.val, i.property⟩)
  have hfi : Function.Injective f := by
    intro x y h
    have h' := congrArg Subtype.val h
    cases x <;> cases y <;> simpa [f,Subtype.ext_iff] using h'
  have hfs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    cases x with
    | inl i => exact ⟨.inl i,rfl⟩
    | inr i => exact ⟨.inr ⟨i,hx⟩,rfl⟩
  let b₀ : γ ⊕ s → α → k := fun i => v (f i).val
  have hb₀ : LinearIndependent k b₀ := (hS.linearIndepOn_extend he).comp _ hfi
  have hr : Set.range b₀ = v '' T := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(f i).val,(f i).property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,hi⟩ := hfs ⟨j,hj⟩
      exact ⟨i,congrArg (fun t : T => v t.val) hi⟩
  have hsp : Submodule.span k (Set.range b₀) = ⊤ := by
    rw [hr,hS.span_image_extend_eq_span_image he]
    apply top_unique
    rw [← (Pi.basisFun k α).span_eq]
    apply Submodule.span_mono
    rintro x ⟨i,rfl⟩
    exact ⟨Sum.inr i,Set.mem_univ _,(Pi.basisFun_apply k α i).symm⟩
  let b := Module.Basis.mk hb₀ hsp.ge
  have hb : ∀ i, b i = b₀ i := Module.Basis.mk_apply hb₀ hsp.ge
  refine ⟨s,b,fun i => hb (.inl i),fun i => hb (.inr i),?_⟩
  intro i j
  rw [hb]
  cases i with
  | inl i => exact ⟨M i j,hM i j,rfl⟩
  | inr i =>
    change ∃ t : ℕ, t ≤ B ∧ (Pi.single i.val (1 : k) : α → k) j = (t : k)
    by_cases h : j = i.val
    · subst j
      exact ⟨1,hB,by simp⟩
    · exact ⟨0,Nat.zero_le _,by simp [Pi.single_eq_of_ne h]⟩


/-- The basis can be ordered so that a prescribed projection row is the
homogeneous denominator, and the remaining projection coordinates retain
the order determined by `Fin.succAbove`. -/
theorem exists_projection_basis_completion_at
    {k α : Type*} [Field k] [CharZero k] [Fintype α] [DecidableEq α] {n : ℕ}
    (M : Fin (n+1) → α → ℕ) {B : ℕ} (hB : 1 ≤ B)
    (hM : ∀ i j, M i j ≤ B)
    (hli : LinearIndependent k (fun i j => (M i j : k))) (i : Fin (n+1)) :
    ∃ (s : Set α) (b : Module.Basis (Option (s ⊕ Fin n)) k (α → k)),
      b none = (fun j => (M i j : k)) ∧
      (∀ j : Fin n, b (some (.inr j)) = fun l => (M (i.succAbove j) l : k)) ∧
      (∀ j : s, b (some (.inl j)) = Pi.single j.val 1) ∧
      ∀ a j, ∃ t : ℕ, t ≤ B ∧ b a j = (t : k) := by
  obtain ⟨s,b,hleft,hright,hbounds⟩ := exists_projection_basis_completion M hB hM hli
  let f : Option (s ⊕ Fin n) → Fin (n+1) ⊕ s :=
    fun a => a.elim (.inl i) (Sum.elim Sum.inr (fun j => .inl (i.succAbove j)))
  have hf : Function.Injective f := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => cases b <;> simp [f,Fin.succAbove_ne,Ne.symm] at h
    | some a =>
      cases b with
      | none => cases a <;> simp [f,Fin.succAbove_ne] at h
      | some b => cases a <;> cases b <;> simpa [f,Fin.succAbove_right_inj] using h
  have hs : Function.Surjective f := by
    intro j
    cases j with
    | inr j => exact ⟨some (.inl j),rfl⟩
    | inl j =>
      by_cases hj : j = i
      · subst j
        exact ⟨none,rfl⟩
      · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨some (.inr j),rfl⟩
  let e := Equiv.ofBijective f ⟨hf,hs⟩
  refine ⟨s,b.reindex e.symm,?_,?_,?_,?_⟩
  · rw [Module.Basis.reindex_apply,Equiv.symm_symm]
    exact hleft i
  · intro j
    rw [Module.Basis.reindex_apply,Equiv.symm_symm]
    exact hleft (i.succAbove j)
  · intro j
    rw [Module.Basis.reindex_apply,Equiv.symm_symm]
    exact hright j
  · intro a j
    rw [Module.Basis.reindex_apply,Equiv.symm_symm]
    exact hbounds (e a) j


/-- The complementary indices may be fixed in advance from the ambient and
projection dimensions, even though the chosen standard rows vary. -/
theorem exists_projection_basis_completion_at_fin
    {k α : Type*} [Field k] [CharZero k] [Fintype α] [DecidableEq α] {n : ℕ}
    (M : Fin (n+1) → α → ℕ) {B : ℕ} (hB : 1 ≤ B)
    (hM : ∀ i j, M i j ≤ B)
    (hli : LinearIndependent k (fun i j => (M i j : k))) (i : Fin (n+1)) :
    let m := Fintype.card α - (n+1)
    ∃ b : Module.Basis (Option (Fin m ⊕ Fin n)) k (α → k),
      b none = (fun j => (M i j : k)) ∧
      (∀ j : Fin n, b (some (.inr j)) = fun l => (M (i.succAbove j) l : k)) ∧
      ∀ a j, ∃ t : ℕ, t ≤ B ∧ b a j = (t : k) := by
  classical
  intro m
  obtain ⟨s,b,h₀,h₁,_,hb⟩ := exists_projection_basis_completion_at M hB hM hli i
  letI : Fintype s := Fintype.ofFinite s
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_pi, Fintype.card_option,
    Fintype.card_sum, Fintype.card_fin] at hc
  have hs : Fintype.card s = m := by dsimp only [m]; omega
  let e : s ≃ Fin m := (Fintype.equivFin s).trans (finCongr hs)
  let E := Equiv.optionCongr (Equiv.sumCongr e (Equiv.refl (Fin n)))
  refine ⟨b.reindex E,?_,?_,?_⟩
  · rw [Module.Basis.reindex_apply]
    exact h₀
  · intro j
    rw [Module.Basis.reindex_apply]
    exact h₁ j
  · intro a j
    rw [Module.Basis.reindex_apply]
    exact hb (E.symm a) j

#print axioms exists_projection_basis_completion
#print axioms exists_projection_basis_completion_at
#print axioms exists_projection_basis_completion_at_fin

end GonalityDensity
