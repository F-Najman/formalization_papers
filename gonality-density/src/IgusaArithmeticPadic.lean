import IgusaArithmeticWild
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.PadicIntegers

/-! # The characteristic-p arithmetic character on the Verschiebung tower -/

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry IgusaOrdinaryScheme
open scoped PadicInt

namespace IgusaArithmetic

noncomputable section

section Lift

variable {A : Type} [Group A] {p : ℕ} [Fact p.Prime]

private theorem padicUnits_ext {u v : ℤ_[p]ˣ}
    (h : ∀ n, PadicInt.unitsToZModPow n u = PadicInt.unitsToZModPow n v) : u = v := by
  apply Units.ext
  exact PadicInt.ext_of_toZModPow.mp (fun n ↦ congrArg Units.val (h n))

variable (χ : ∀ n : ℕ, A →* (ZMod (p ^ n))ˣ)
variable (hχ : ∀ (m n : ℕ) (h : m ≤ n) (σ : A),
    ZMod.unitsMap (pow_dvd_pow p h) (χ n σ) = χ m σ)

include hχ in
private theorem exists_padicUnitsLift (σ : A) :
    ∃ a : ℤ_[p]ˣ, ∀ n, PadicInt.unitsToZModPow n a = χ n σ := by
  let Y (n : ℕ) := {a : ℤ_[p]ˣ | PadicInt.unitsToZModPow n a = χ n σ}
  have hClosed (n : ℕ) : IsClosed (Y n) :=
    isClosed_singleton.preimage (PadicInt.unitsToZModPow (p := p) n).continuous
  have hFinite (s : Finset ℕ) : (⋂ n ∈ s, Y n).Nonempty := by
    let m := s.sup id
    obtain ⟨a, ha⟩ := PadicInt.unitsToZModPow_surjective m (χ m σ)
    refine ⟨a, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hn ↦ ?_⟩
    have hnm : n ≤ m := Finset.le_sup (f := id) hn
    change PadicInt.unitsToZModPow n a = _
    rw [← hχ n m hnm σ, ← ha, PadicInt.unitsMap_unitsToZModPow]
  obtain ⟨a, ha⟩ := CompactSpace.iInter_nonempty hClosed hFinite
  exact ⟨a, Set.mem_iInter.mp ha⟩

private def padicUnitsLift : A →* ℤ_[p]ˣ where
  toFun σ := (exists_padicUnitsLift χ hχ σ).choose
  map_one' := padicUnits_ext fun n ↦ by
    rw [(exists_padicUnitsLift χ hχ 1).choose_spec n, map_one, map_one]
  map_mul' σ τ := padicUnits_ext fun n ↦ by
    rw [map_mul, (exists_padicUnitsLift χ hχ (σ * τ)).choose_spec n,
      (exists_padicUnitsLift χ hχ σ).choose_spec n,
      (exists_padicUnitsLift χ hχ τ).choose_spec n, map_mul]

private theorem padicUnitsLift_spec (n : ℕ) (σ : A) :
    PadicInt.unitsToZModPow n (padicUnitsLift χ hχ σ) = χ n σ :=
  (exists_padicUnitsLift χ hχ σ).choose_spec n

end Lift

variable {F L : Type} [Field F] [Field L] [IsSepClosed L] [Algebra F L]
variable (E : EllipticCurveGeom (Spec (.of F))) (p : ℕ) [Fact p.Prime]
    (hF : (p : Γ(Spec (.of F), ⊤)) = 0) (hOrd : IsGeometricallyOrdinary E p)

private theorem ordinaryVerschiebungAction_compatible {m n : ℕ} (h : m ≤ n)
    (σ : L ≃ₐ[F] L) :
    ZMod.unitsMap (pow_dvd_pow p h) (ordinaryVerschiebungAction E p hF n hOrd σ) =
      ordinaryVerschiebungAction E p hF m hOrd σ := by
  cases m with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ m =>
    induction n, h using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hc := DFunLike.congr_fun
        (ZMod.unitsMap_comp (pow_dvd_pow p hk) (pow_dvd_pow p (Nat.le_succ k)))
        (ordinaryVerschiebungAction E p hF (k + 1) hOrd σ)
      rw [← hc]
      change ZMod.unitsMap (pow_dvd_pow p hk)
        (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ k))
          (ordinaryVerschiebungAction E p hF (k + 1) hOrd σ)) = _
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [ordinaryVerschiebungAction_transition]
      exact ih

/-- The arithmetic character of the iterated Verschiebung tower in the units of
the p-adic integers. -/
def ordinaryVerschiebungPadicAction : (L ≃ₐ[F] L) →* ℤ_[p]ˣ :=
  padicUnitsLift (fun n ↦ ordinaryVerschiebungAction E p hF n hOrd)
    (fun _ _ h σ ↦ ordinaryVerschiebungAction_compatible E p hF hOrd h σ)

/-- Reduction of the p-adic character gives the actual finite Verschiebung action. -/
@[simp] theorem ordinaryVerschiebungPadicAction_spec (n : ℕ) (σ : L ≃ₐ[F] L) :
    PadicInt.unitsToZModPow n (ordinaryVerschiebungPadicAction E p hF hOrd σ) =
      ordinaryVerschiebungAction E p hF n hOrd σ :=
  padicUnitsLift_spec _ _ n σ

#print axioms ordinaryVerschiebungPadicAction
#print axioms ordinaryVerschiebungPadicAction_spec

end
end IgusaArithmetic
