import DensityMordellLangOriginalIsolatedProjection
import DensityMordellLangMixedSliceFlag
import DensityMordellLangPowerSliceArithmetic

/-! # Transporting the isolated cut to transverse and parameter coordinates -/

namespace GonalityDensity

open MvPolynomial Finset Height AdmissibleAbsValues

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A ring isomorphism preserves the length at the corresponding isolated cut. -/
theorem localCutIntersectionLength_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I p : Ideal R) [p.IsPrime] [((p.map e) : Ideal S).IsPrime] :
    localCutIntersectionLength I p = localCutIntersectionLength (I.map e) (p.map e) := by
  let q := p.map e
  have hc : q.comap e = p := Ideal.comap_map_of_bijective e e.bijective
  have hM : p.primeCompl.map e.toMonoidHom = q.primeCompl := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    constructor
    · rintro ⟨a, ha, he⟩
      change e a = e y at he
      have h := e.injective he
      subst a
      intro hq
      apply ha
      rw [← hc]
      exact hq
    · intro hy
      exact ⟨y, fun hp ↦ hy (Ideal.mem_map_of_mem e hp), rfl⟩
  let E := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p)
    (Localization.AtPrime q) e hM
  unfold localCutIntersectionLength
  apply cut_length_of_ringEquiv E
  change (I.map e.toRingHom).map (algebraMap S (Localization.AtPrime q)) =
    (I.map (algebraMap R (Localization.AtPrime p))).map E.toRingHom
  rw [Ideal.map_map, Ideal.map_map]
  apply congrArg (fun φ : R →+* Localization.AtPrime q ↦ I.map φ)
  apply RingHom.ext
  intro x
  exact (IsLocalization.ringEquivOfRingEquiv_eq hM x).symm

/-- The selected independent coordinates may be numbered on the right, with exactly
the height of the prime many transverse coordinates on the left. -/
theorem exists_equiv_sum_of_residue_projection {k τ : Type*} [Field k] [Finite τ]
    (p : Ideal (MvPolynomial τ k)) [p.IsPrime] {r : ℕ} (pick : Fin r → τ)
    (hdim : ringKrullDim (MvPolynomial τ k ⧸ p) = (r : WithBot ℕ∞))
    (hi : Function.Injective pick) :
    ∃ e : Fin p.height.toNat ⊕ Fin r ≃ τ,
      (∀ j, e (.inr j) = pick j) ∧ (∀ j, e (.inl j) ∉ Set.range pick) := by
  classical
  let S := Set.range pick
  let ep := Equiv.ofInjective pick hi
  have hc : Nat.card (Sᶜ : Set τ) + r = Nat.card τ := by
    rw [← Nat.card_fin r, Nat.card_congr ep, add_comm, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl S)
  have h := p.height_add_ringKrullDim_quotient_of_finiteType k
  rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, ← hc, Nat.cast_add] at h
  change (↑(p.height + (r : ℕ∞)) : WithBot ℕ∞) =
    ↑((Nat.card (Sᶜ : Set τ) : ℕ∞) + (r : ℕ∞)) at h
  have hheight := ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top _) (WithBot.coe_injective h)
  have hn := congrArg ENat.toNat hheight
  rw [ENat.toNat_natCast] at hn
  let ec : Fin p.height.toNat ≃ (Sᶜ : Set τ) :=
    (finCongr hn).trans (Finite.equivFin _).symm
  let e := (Equiv.sumCongr ec ep).trans ((Equiv.sumComm (Sᶜ : Set τ) S).trans (Equiv.Set.sumCompl S))
  exact ⟨e, fun _ ↦ rfl, fun j ↦ (ec j).property⟩

/-- Algebraic independence of the chosen residue coordinates is unchanged by
renumbering all variables. -/
theorem residue_projection_independent_of_rename {k τ : Type*} [Field k]
    (p : Ideal (MvPolynomial τ k)) [p.IsPrime] {s r : ℕ}
    (e : (Fin s ⊕ Fin r) ≃ τ)
    [((p.map (renameEquiv k e.symm)) : Ideal (MvPolynomial (Fin s ⊕ Fin r) k)).IsPrime]
    (h : AlgebraicIndependent k (residueCoordinates p ∘ e ∘ Sum.inr)) :
    AlgebraicIndependent k (residueCoordinates (p.map (renameEquiv k e.symm)) ∘ Sum.inr) := by
  let E := renameEquiv k e
  let q := p.map (renameEquiv k e.symm)
  have hq : q = p.comap E := by
    change p.map E.symm = p.comap E
    exact Ideal.map_symm (f := E.toRingEquiv)
  apply algebraicIndependent_iff.mpr
  intro F hF
  apply algebraicIndependent_iff.mp h F
  have hF' : rename Sum.inr F ∈ q := by
    rwa [← aeval_rename, aeval_residueCoordinates, Ideal.algebraMap_residueField_eq_zero] at hF
  rw [hq] at hF'
  have hm : rename (e ∘ Sum.inr) F ∈ p := by
    change rename e (rename Sum.inr F) ∈ p at hF'
    rwa [rename_rename] at hF'
  rw [← aeval_rename, aeval_residueCoordinates, Ideal.algebraMap_residueField_eq_zero]
  exact hm

end GonalityDensity

#print axioms GonalityDensity.localCutIntersectionLength_map_equiv
#print axioms GonalityDensity.exists_equiv_sum_of_residue_projection
#print axioms GonalityDensity.residue_projection_independent_of_rename
