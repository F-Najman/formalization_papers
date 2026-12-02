import DensityMordellLangDerivativeBlockProduct
import DensityMordellLangBoundedCuttingEquations

/-! # Preserving the selected component during a projective hypersurface cut -/

namespace GonalityDensity

open MvPolynomial Finset

/-- A bounded integral member of a pencil avoids every listed ideal when its
direction lies outside each ideal. -/
theorem exists_small_pencil_avoiding_ideals {k R ι : Type*}
    [Field k] [CharZero k] [CommRing R] [Algebra k R] [Fintype ι]
    (Q P : R) (J : ι → Ideal R) (hP : ∀ i, P ∉ J i) :
    ∃ c : ℕ, c ≤ Fintype.card ι ∧ ∀ i, Q + (c : k) • P ∉ J i := by
  classical
  let V (i : ι) := (J i).restrictScalars k
  have hv (i : ι) : ∃ x : Unit → k, Q + ∑ j : Unit, x j • P ∉ V i := by
    by_cases h : Q ∈ J i
    · refine ⟨fun _ ↦ 1, ?_⟩
      simp only [Fintype.sum_unique, one_smul]
      intro hq
      exact hP i ((J i).add_mem_iff_right h |>.mp hq)
    · exact ⟨fun _ ↦ 0, by simpa [V] using h⟩
  obtain ⟨c,hc,ha⟩ := exists_small_affine_combination_avoiding_submodules
    Q (fun _ : Unit ↦ P) V hv
  exact ⟨c (), by simpa using hc, fun i ↦ by simpa [V] using ha i⟩

/-- A homogeneous pencil cutting every component of the old variety.
On the distinguished component it has exactly the zero set of the prescribed
cut, including at the boundary of the projection chart. -/
theorem exists_homogeneous_component_pencil {k σ ι : Type*}
    [Field k] [CharZero k] [Fintype ι]
    {d e : ℕ} (hd : 0 < d) (he : 0 < e) (Q P : MvPolynomial σ k)
    (hQ : Q.IsHomogeneous d) (hP : P.IsHomogeneous e)
    (p : Ideal (MvPolynomial σ k)) [p.IsPrime] (hQp : Q ∉ p) (hPp : P ∈ p)
    (J : ι → Ideal (MvPolynomial σ k)) [∀ i, (J i).IsPrime] (hPJ : ∀ i, P ∉ J i) :
    ∃ c : ℕ, c ≤ Fintype.card ι ∧
      let G := Q^e + C (c : k)*P^d
      G.IsHomogeneous (d*e) ∧ G ∉ p ∧ (∀ i, G ∉ J i) ∧
      ∀ m : Ideal (MvPolynomial σ k), ∀ [m.IsPrime], p ≤ m → (G ∈ m ↔ Q ∈ m) := by
  obtain ⟨c,hc,ha⟩ := exists_small_pencil_avoiding_ideals (k := k) (Q^e) (P^d) J
    (fun i h ↦ hPJ i ((inferInstance : (J i).IsPrime).mem_of_pow_mem d h))
  have hs : (c : k) • P^d = C (c : k)*P^d := Algebra.smul_def _ _
  have mem (m : Ideal (MvPolynomial σ k)) [m.IsPrime] (hm : p ≤ m) :
      Q^e + C (c : k)*P^d ∈ m ↔ Q ∈ m := by
    have hh := m.mul_mem_left (C (c : k)) (m.pow_mem_of_mem (hm hPp) d hd)
    rw [m.add_mem_iff_left hh]
    exact ⟨fun h ↦ (inferInstance : m.IsPrime).mem_of_pow_mem e h, fun h ↦ m.pow_mem_of_mem h e he⟩
  refine ⟨c,hc,?_,fun h ↦ hQp ((mem p le_rfl).mp h),fun i ↦ hs ▸ ha i,fun m _ ↦ mem m⟩
  exact (hQ.pow e).add (by simpa only [Nat.mul_comm e d] using ((hP.pow d).C_mul (c : k)))

/-- The expected absolute height follows from the dimension formula on the
selected factor and on the ambient polynomial ring. -/
theorem height_eq_succ_of_component_dimension_drop {k σ : Type*} [Field k] [Finite σ]
    (p a : Ideal (MvPolynomial σ k)) [p.IsPrime] [a.IsPrime]
    (h : (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ k ⧸ a) =
      ringKrullDim (MvPolynomial σ k ⧸ p)) :
    a.height = p.height + 1 := by
  obtain ⟨r,_,hd,_⟩ := exists_mixedSlice_weighted_coordinates a (fun _ ↦ (0 : Fin 1))
  have hp := p.height_add_ringKrullDim_quotient_of_finiteType k
  have ha := a.height_add_ringKrullDim_quotient_of_finiteType k
  rw [← h, hd, ← add_assoc] at hp
  rw [hd] at ha
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top r)
    (WithBot.coe_injective (ha.trans hp.symm))

/-- If every old component has height `s` and the new equation misses
each generic point, every component of its intersection with a selected
old component is still a component of the whole new cut. -/
theorem exists_pure_cut_component_through {k σ : Type*} [Field k] [Finite σ]
    (I p m : Ideal (MvPolynomial σ k)) [m.IsPrime] {s : ℕ}
    (hp : p ∈ I.minimalPrimes) (hpm : p ≤ m)
    (hheight : ∀ q ∈ I.minimalPrimes, q.height = s) (G : MvPolynomial σ k)
    (hG : ∀ q ∈ I.minimalPrimes, G ∉ q) (hGm : G ∈ m) :
    ∃ a : Ideal (MvPolynomial σ k), a ∈ (p ⊔ Ideal.span {G}).minimalPrimes ∧
      a ∈ (I ⊔ Ideal.span {G}).minimalPrimes ∧ p < a ∧ a ≤ m ∧ a.height = s+1 ∧
      (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ k ⧸ a) =
        ringKrullDim (MvPolynomial σ k ⧸ p) := by
  let : p.IsPrime := hp.isPrime
  obtain ⟨a,ha,hpa,ham,_,hd,_⟩ := exists_principal_cut_component (k := k) p m hpm G
    (hG p hp) hGm
  let : a.IsPrime := ha.isPrime
  have hah : a.height = s+1 := by rw [height_eq_succ_of_component_dimension_drop p a hd, hheight p hp]
  have hIa : I ⊔ Ideal.span {G} ≤ a := (sup_le_sup_right hp.le _).trans ha.le
  obtain ⟨b,hb,hba⟩ := Ideal.exists_minimalPrimes_le hIa
  let : b.IsPrime := hb.isPrime
  obtain ⟨q,hq,hqb⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hb.le : I ≤ b)
  let : q.IsPrime := hq.isPrime
  have hGb : G ∈ b := (le_sup_right.trans hb.le) (Ideal.mem_span_singleton_self G)
  have hlt : q < b := lt_of_le_of_ne hqb (fun h ↦ hG q hq (h.symm ▸ hGb))
  have hbh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  rw [hheight q hq, ← hah] at hbh
  have hba' := b.eq_of_le_of_height_le hba hbh
  exact ⟨a,ha,hba' ▸ hb,hpa,ham,hah,hd⟩

/-- Proper cutting of an equidimensional affine cone increases the height of
every minimal prime by one, so the hypotheses for the next cut are preserved. -/
theorem height_minimalPrime_of_pure_cut {k σ : Type*} [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) {s : ℕ}
    (hheight : ∀ q ∈ I.minimalPrimes, q.height = s) (G : MvPolynomial σ k)
    (hG : ∀ q ∈ I.minimalPrimes, G ∉ q) (b : Ideal (MvPolynomial σ k))
    (hb : b ∈ (I ⊔ Ideal.span {G}).minimalPrimes) : b.height = s+1 := by
  let : b.IsPrime := hb.isPrime
  obtain ⟨p,hp,hpb⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hb.le : I ≤ b)
  obtain ⟨a,_,ha,_,hab,hh,_⟩ := exists_pure_cut_component_through I p b hp hpb hheight G hG
    ((le_sup_right.trans hb.le) (Ideal.mem_span_singleton_self G))
  exact (hab.antisymm (hb.2 ha.1 hab)) ▸ hh

/-- On the selected component equality of prime-ideal zero sets preserves
each of the actual minimal primes of the prescribed cut. -/
theorem selected_cut_minimalPrimes_eq {R : Type*} [CommRing R]
    (p : Ideal R) (G Q : R)
    (h : ∀ m : Ideal R, ∀ [m.IsPrime], p ≤ m → (G ∈ m ↔ Q ∈ m)) :
    (p ⊔ Ideal.span {G}).minimalPrimes = (p ⊔ Ideal.span {Q}).minimalPrimes := by
  have he (m : Ideal R) [m.IsPrime] :
      p ⊔ Ideal.span {G} ≤ m ↔ p ⊔ Ideal.span {Q} ≤ m := by
    simp only [sup_le_iff, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact and_congr_right (fun hp ↦ h m hp)
  ext a
  change Minimal (fun b : Ideal R ↦ b.IsPrime ∧ p ⊔ Ideal.span {G} ≤ b) a ↔
    Minimal (fun b : Ideal R ↦ b.IsPrime ∧ p ⊔ Ideal.span {Q} ≤ b) a
  have heq : (fun b : Ideal R ↦ b.IsPrime ∧ p ⊔ Ideal.span {G} ≤ b) =
      fun b : Ideal R ↦ b.IsPrime ∧ p ⊔ Ideal.span {Q} ≤ b := by
    funext b
    exact propext (and_congr_right fun _ ↦ he b)
  rw [heq]

end GonalityDensity

#print axioms GonalityDensity.exists_homogeneous_component_pencil
#print axioms GonalityDensity.exists_pure_cut_component_through
