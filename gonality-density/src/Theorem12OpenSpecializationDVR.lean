import Theorem12OpenSpecializationCoordinate
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
import TauCeti.FieldTheory.FunctionField.ConstantField

/-! # Gonality specialization at an unramified vertical valuation -/

open IsLocalRing TauCeti
open scoped IntermediateField Topology

namespace Theorem12.OpenSpecialization

noncomputable section

variable {K F ΓK ΓF : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓF]
  (vK : Valuation K ΓK) (vF : Valuation F ΓF) [vK.HasExtension vF]

local notation "A" => vK.valuationSubring
local notation "B" => vF.valuationSubring
local notation "k" => ResidueField A
local notation "L" => ResidueField B

/-- Every integral point in the closure of the constant field has constant residue. -/
private theorem residue_exists_base_of_closure (z : B) :
    letI : Valued F ΓF := Valued.mk' vF
    (z : F) ∈ closure (Set.range (algebraMap K F)) →
      ∃ c : k, algebraMap k L c = residue B z := by
  let : Valued F ΓF := Valued.mk' vF
  intro hz
  have hball : {y : F | vF (y - (z : F)) < 1} ∈ 𝓝 (z : F) := by
    apply Valued.mem_nhds.mpr
    refine ⟨1, fun _ hy ↦ ?_⟩
    exact vF.restrict_lt_one_iff.mp hy
  obtain ⟨_, hy, ⟨a, rfl⟩⟩ := mem_closure_iff_nhds.mp hz _ hball
  have ha : vF (algebraMap K F a) ≤ 1 := by
    have h := vF.map_add (algebraMap K F a - (z : F)) (z : F)
    rw [sub_add_cancel] at h
    exact h.trans (max_le hy.le z.property)
  let a' : A := ⟨a, (Valuation.HasExtension.val_map_le_one_iff vK vF _).mp ha⟩
  refine ⟨residue A a', ?_⟩
  rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    vF.mem_maximalIdeal_iff]
  exact hy

variable [MulArchimedean ΓF]

/-- Approximation by constants modulo every power of a nonunit puts a coordinate in the closure
of the constant field. -/
private theorem mem_closure_of_approx (x : B) (π : A)
    (hπ : Irreducible (algebraMap A B π))
    (ha : ∀ n : ℕ, ∃ c : A, ∃ z : B, x = algebraMap A B c + algebraMap A B π ^ n * z) :
    letI : Valued F ΓF := Valued.mk' vF
    (x : F) ∈ closure (Set.range (algebraMap K F)) := by
  let : Valued F ΓF := Valued.mk' vF
  rw [mem_closure_iff_nhds]
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
  have hπlt : vF (algebraMap K F (π : K)) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  let γ' := Units.map (MonoidWithZeroHom.ValueGroup₀.embedding
    (f := (vF : F →*₀ ΓF))).toMonoidHom (show vF.ValueGroup₀ˣ from γ)
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hπlt γ'
  obtain ⟨c, z, hz⟩ := ha n
  refine ⟨algebraMap K F (c : K), hγ ?_, ⟨c, rfl⟩⟩
  change vF.restrict (algebraMap K F (c : K) - (x : F)) < γ.val
  rw [vF.restrict_lt_iff_lt_embedding]
  have hd : algebraMap A B c - x = -(algebraMap A B π ^ n * z) := by rw [hz]; ring
  change vF ((algebraMap A B c - x : B) : F) < γ'.val
  rw [hd]
  change vF (-(algebraMap K F (π : K) ^ n * (z : F))) < γ'.val
  rw [Valuation.map_neg, map_mul, map_pow]
  exact (mul_le_of_le_one_right' z.property).trans_lt hn

/-- For a totally unramified vertical valuation, a generator of a finite rational subextension
can be replaced by an integral generator of the same subextension with transcendental residue. -/
theorem exists_coordinate_with_transcendental_residue [IsDiscreteValuationRing B]
    (π : A) (hπ : Irreducible (algebraMap A B π)) (hL : IsFunctionField k L)
    (hex : IsIntegrallyClosedIn k L) (x : B) [FiniteDimensional K⟮(x : F)⟯ F] :
    ∃ z : B, K⟮(z : F)⟯ = K⟮(x : F)⟯ ∧ Transcendental k (residue B z) := by
  by_contra! hno
  have hπ0 : (π : K) ≠ 0 := by
    intro h
    apply hπ.ne_zero
    exact Subtype.ext (by change algebraMap K F (π : K) = 0; simp [h])
  have approx (n : ℕ) : ∃ c : A, ∃ z : B, x = algebraMap A B c + algebraMap A B π ^ n * z := by
    induction n with
    | zero => exact ⟨0, x, by simp⟩
    | succ n ih =>
      obtain ⟨c, z, hz⟩ := ih
      have hrel : (x : F) = algebraMap K F (c : K) +
          algebraMap K F ((π : K) ^ n) * (z : F) := by
        simpa only [map_add, map_mul, map_pow, ValuationSubring.algebraMap_apply,
          Valuation.HasExtension.coe_algebraMap_valuationSubring_eq]
          using congrArg (algebraMap B F) hz
      have hgen : K⟮(z : F)⟯ = K⟮(x : F)⟯ := by
        let b : K := (π : K) ^ n
        have hb : b ≠ 0 := pow_ne_zero _ hπ0
        have hz' : (z : F) = ((x : F) + algebraMap K F (-(c : K))) * algebraMap K F b⁻¹ := by
          rw [hrel, map_neg, map_inv₀]
          change _ = (_ + algebraMap K F b * _ + -_) * _
          rw [← div_eq_mul_inv, eq_div_iff ((map_ne_zero _).mpr hb)]
          ring
        rw [hz', IntermediateField.adjoin_simple_mul_algebraMap _ _ (inv_ne_zero hb),
          IntermediateField.adjoin_simple_add_algebraMap]
      have hza' : IsAlgebraic k (residue B z) := by simpa only [Transcendental, not_not] using hno z hgen
      obtain ⟨a, ha⟩ := (hL.isAlgebraic_iff_mem_range_algebraMap hL hex).mp hza'
      obtain ⟨a₀, rfl⟩ := residue_surjective (R := A) a
      have hza : z - algebraMap A B a₀ ∈ maximalIdeal B := by
        rw [← residue_eq_zero_iff, map_sub, ← ResidueField.algebraMap_residue, ha, sub_self]
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hza
      obtain ⟨z', hz'⟩ := hza
      refine ⟨c + π ^ n * a₀, z', ?_⟩
      have hz'' : z = algebraMap A B a₀ + algebraMap A B π * z' := by
        rw [← hz']; ring
      rw [hz, hz'', map_add, map_mul, map_pow, pow_succ]
      ring
  let : Valued F ΓF := Valued.mk' vF
  let C := (algebraMap K F).fieldRange
  let D : IntermediateField K F :=
    { C.topologicalClosure.toSubring with
      algebraMap_mem' := fun a ↦ C.le_topologicalClosure (RingHom.mem_fieldRange_self _ a)
      inv_mem' := fun _ h ↦ C.topologicalClosure.inv_mem h }
  have hxD : (x : F) ∈ D := mem_closure_of_approx vK vF x π hπ approx
  have hD : K⟮(x : F)⟯ ≤ D := IntermediateField.adjoin_simple_le_iff.mpr hxD
  let w := intermediateValuation vF K⟮(x : F)⟯
  let O := w.valuationSubring
  let f := intermediateResidueEmbedding vK vF K⟮(x : F)⟯
  have hs : Function.Surjective (algebraMap k (ResidueField O)) := by
    intro a
    obtain ⟨z, rfl⟩ := residue_surjective a
    let Z : B := algebraMap O B z
    have hZ : (Z : F) ∈ D := hD (show (Z : F) ∈ K⟮(x : F)⟯ from (z : K⟮(x : F)⟯).property)
    obtain ⟨c, hc⟩ := residue_exists_base_of_closure vK vF Z hZ
    exact ⟨c, f.injective ((f.commutes c).trans hc)⟩
  have h₁ : FiniteDimensional k (ResidueField O) :=
    Module.Finite.of_surjective (Algebra.linearMap k (ResidueField O)) hs
  have h₂ : FiniteDimensional (ResidueField O) L := residue_finite w vF
  have h₃ : FiniteDimensional k L := Module.Finite.trans (ResidueField O) L
  obtain ⟨t, ht⟩ := hL.exists_transcendental
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)

/-- Gonality specializes at a discrete valuation whose uniformizer comes from the ground field,
provided the residue extension has exact constants. No compactification is needed. -/
theorem gonality_residue_le [IsDiscreteValuationRing B]
    (π : A) (hπ : Irreducible (algebraMap A B π)) (hF : IsFunctionField K F)
    (hL : IsFunctionField k L) (hex : IsIntegrallyClosedIn k L) :
    gonality k L ≤ gonality K F := by
  obtain ⟨u, hu, hdeg⟩ := exists_finrank_adjoin_eq_gonality hF
  have hfin : FiniteDimensional K⟮u⟯ F := hF.finiteDimensional_adjoin hu
  obtain ⟨x, hx⟩ : ∃ x : B, K⟮(x : F)⟯ = K⟮u⟯ := by
    rcases vF.valuationSubring.mem_or_inv_mem u with h | h
    · exact ⟨⟨u, h⟩, rfl⟩
    · exact ⟨⟨u⁻¹, h⟩, IntermediateField.adjoin_simple_inv (K := K) u⟩
  have : FiniteDimensional K⟮(x : F)⟯ F := hx.symm ▸ hfin
  obtain ⟨z, hz, hzt⟩ := exists_coordinate_with_transcendental_residue vK vF π hπ hL hex x
  have : FiniteDimensional K⟮(z : F)⟯ F := (hz.trans hx).symm ▸ hfin
  exact (gonality_residue_le_of_coordinate vK vF z hzt).trans_eq (by rw [hz, hx, hdeg])

#print axioms exists_coordinate_with_transcendental_residue
#print axioms gonality_residue_le

end

end Theorem12.OpenSpecialization
