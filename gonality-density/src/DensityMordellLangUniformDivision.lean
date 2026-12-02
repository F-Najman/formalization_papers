import DensityMordellLangHeightDescent
import Mathlib.RepresentationTheory.Invariants

/-!
# Weak Mordell–Weil from a uniform division extension

For a finite Galois group, the cocycles of divisions of invariant
points take values in the finite torsion kernel. Equality of the
cocycles makes the difference of divisions invariant.
-/

namespace GonalityDensity

noncomputable section

variable {Γ A : Type*} [Group Γ] [AddCommGroup A]

private theorem finite_invariant_weakQuotient_of_divided_differences [Finite Γ]
    (ρ : Representation ℤ Γ A) (n : ℕ) [Finite {t : A // n • t = 0}]
    {B : Type*} [Finite B]
    (f : (ρ.invariants ⧸ multiplicationRange (↥ρ.invariants) n) → B)
    (hDivide : ∀ x y : ρ.invariants,
      f ((multiplicationRange (↥ρ.invariants) n).mkQ x) =
        f ((multiplicationRange (↥ρ.invariants) n).mkQ y) →
      ∃ z : A, n • z = x.val - y.val) :
    Finite (ρ.invariants ⧸ multiplicationRange (↥ρ.invariants) n) := by
  let M := ρ.invariants
  let U := multiplicationRange (↥M) n
  choose z hz using U.mkQ_surjective
  have hRep (b : Set.range f) : ∃ q, f q = b.val := b.property
  choose a ha using hRep
  let r (q : M ⧸ U) := a ⟨f q, Set.mem_range_self q⟩
  have hr (q : M ⧸ U) : f (r q) = f q := ha _
  have hDiv (q : M ⧸ U) : ∃ y : A, n • y = (z q).val - (z (r q)).val := by
    apply hDivide
    rw [hz, hz, hr]
  choose d hd using hDiv
  let c (q : M ⧸ U) (g : Γ) : {t : A // n • t = 0} :=
    ⟨ρ g (d q) - d q, by
      rw [nsmul_sub, ← map_nsmul, hd]
      rw [map_sub, (ρ.mem_invariants _).mp (z q).property g,
        (ρ.mem_invariants _).mp (z (r q)).property g, sub_self]⟩
  refine Finite.of_injective (fun q => (f q, c q)) (fun q q' h => ?_)
  have hF : f q = f q' := congrArg Prod.fst h
  have hR : r q = r q' := congrArg a (Subtype.ext hF)
  have hqq : c q = c q' := congrArg Prod.snd h
  have hFixed (g : Γ) : ρ g (d q - d q') = d q - d q' := by
    have h := congrArg (fun f : Γ → {t : A // n • t = 0} => (f g).val) hqq
    change ρ g (d q) - d q = ρ g (d q') - d q' at h
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp h
  let x : M := ⟨d q - d q', hFixed⟩
  have he : n • x = z q - z q' := by
    apply Subtype.ext
    change n • (d q - d q') = (z q).val - (z q').val
    rw [nsmul_sub, hd, hd, hR, sub_sub_sub_cancel_right]
  have hKer : z q - z q' ∈ U := ⟨x, he⟩
  have hZero : U.mkQ (z q - z q') = 0 := by
    rw [← LinearMap.mem_ker, U.ker_mkQ]
    exact hKer
  rw [map_sub, hz, hz, sub_eq_zero] at hZero
  exact hZero

/-- Weak Mordell–Weil descends to the invariants of a finite group.
The kernel of the map of quotients is controlled by finite torsion. -/
theorem finite_invariant_weakQuotient_of_finite_weakQuotient [Finite Γ]
    (ρ : Representation ℤ Γ A) (n : ℕ) [Finite {t : A // n • t = 0}]
    [Finite (A ⧸ multiplicationRange A n)] :
    Finite (ρ.invariants ⧸ multiplicationRange (↥ρ.invariants) n) := by
  let M := ρ.invariants
  let U := multiplicationRange (↥M) n
  let V := multiplicationRange A n
  have hMap : U ≤ V.comap M.subtype := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  let f := U.mapQ V M.subtype hMap
  refine finite_invariant_weakQuotient_of_divided_differences ρ n f (fun x y h => ?_)
  have hx (t : M) : f (U.mkQ t) = V.mkQ t.val := by
    exact DFunLike.congr_fun (U.mapQ_mkQ V M.subtype (h := hMap)) t
  change f (U.mkQ x) = f (U.mkQ y) at h
  rw [hx, hx] at h
  have hZero : V.mkQ (x.val - y.val) = 0 := by rw [map_sub, h, sub_self]
  have hMem : x.val - y.val ∈ V := by
    rw [← V.ker_mkQ]
    exact hZero
  exact hMem

/-- If every invariant point is divisible over one fixed finite
extension and the torsion kernel is finite, then the invariant points
modulo multiples form a finite set. -/
theorem finite_invariant_weakQuotient_of_uniform_divisions [Finite Γ]
    (ρ : Representation ℤ Γ A) (n : ℕ) [Finite {t : A // n • t = 0}]
    (hDivide : ∀ x : ρ.invariants, ∃ y : A, n • y = x.val) :
    Finite (ρ.invariants ⧸ multiplicationRange (↥ρ.invariants) n) :=
  finite_invariant_weakQuotient_of_divided_differences ρ n (fun _ => ())
    (fun x y _ => hDivide (x - y))

/-- A nonnegative quadratic Northcott height gives finite generation of
invariant points when divisions can all be made over one finite extension. -/
theorem moduleFinite_invariants_of_uniform_divisions [Finite Γ]
    (ρ : Representation ℤ Γ A) (n : ℕ) (hn : 2 ≤ n) [Finite {t : A // n • t = 0}]
    (hDivide : ∀ x : ρ.invariants, ∃ y : A, n • y = x.val)
    (Q : QuadraticMap ℤ (↥ρ.invariants) ℝ) [Northcott Q] (hQ : ∀ x, 0 ≤ Q x) :
    Module.Finite ℤ (↥ρ.invariants) := by
  have hFinite := finite_invariant_weakQuotient_of_uniform_divisions ρ n hDivide
  exact moduleFinite_of_weakMordellWeil_and_quadraticNorthcott n hn Q hQ

end
end GonalityDensity

#print axioms GonalityDensity.finite_invariant_weakQuotient_of_uniform_divisions
#print axioms GonalityDensity.finite_invariant_weakQuotient_of_finite_weakQuotient
#print axioms GonalityDensity.moduleFinite_invariants_of_uniform_divisions
