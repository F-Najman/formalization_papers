import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
import TauCeti.FieldTheory.FunctionField.Gonality.Basic
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.RingTheory.Localization.AtPrime.FractionRing

/-!
# The statements of the main results (challenge)

F. Najman, *Lower bounds for the gonality and the minimum density degree of modular curves*.

Everything above the section `Theorems` is copied verbatim from `src/PaperStatement.lean`; only
this docstring differs. The theorems are stated with `sorry`. Comparator, with `comparator.json`,
checks that the library proves them, about these definitions, using only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

The challenge imports only Mathlib and Tau Ceti, at the commits pinned in `lake-manifest.json`,
and their definitions are trusted: in particular Tau Ceti's fine moduli scheme `EllObj.yOne`
(`Y₁(N)` with its universal elliptic curve and point), `TauCeti.gonality`, the compactified
quotient `CompactifiedQuotient` and its meromorphic functions `MeromorphicFunction`,
`TauCeti.Isogeny`, `Scheme.iterateFrobenius`, `EllipticCurveGeom.j` and
`WeierstrassCurve.HasGeometricCM`. Not covered: Theorem 1.2 in characteristic `ℓ` and
Theorem 1.3 b) (see the README).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open TauCeti.AlgebraicGeometry
open scoped MatrixGroups

namespace GonalityDelta

/-! ## Closed points of given degree, the minimum density degree and gonality -/

section Points

variable {k : Type} [Field k] {C : Scheme.{0}}

/-- The closed points of `C` whose residue field has degree `d` over `k`. -/
def pointsOfDegree (f : C ⟶ Spec (.of k)) (d : ℕ) : Set C :=
  {x | IsClosed ({x} : Set C) ∧ f.residueDegree x = d}

/-- The minimum density degree `δ(C)`: the least positive `d` such that `C` has infinitely many
closed points of degree `d` (and `0` if there is no such `d`). -/
noncomputable def minimumDensityDegree (f : C ⟶ Spec (.of k)) : ℕ :=
  sInf {d | 0 < d ∧ (pointsOfDegree f d).Infinite}

/-- A closed point `x` of `C` is sporadic if `C` has only finitely many closed points of degree at
most the degree of `x`. -/
def IsSporadic (f : C ⟶ Spec (.of k)) (x : C) : Prop :=
  IsClosed ({x} : Set C) ∧
    {y : C | IsClosed ({y} : Set C) ∧ f.residueDegree y ≤ f.residueDegree x}.Finite

/-- The gonality `gon_k C` of a geometrically integral `C` over `k`: the least degree `[k(C) : k(t)]`
over `t ∈ k(C)` transcendental over `k` (Tau Ceti's `TauCeti.gonality`). For a smooth proper curve
this is the least degree of a non-constant morphism `C → ℙ¹_k`. -/
noncomputable def gonality (f : C ⟶ Spec (.of k)) [GeometricallyIntegral f] : ℕ :=
  letI : C.Over (Spec (.of k)) := ⟨f⟩
  letI : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton f
  TauCeti.gonality k C.functionField

end Points

/-! ## Equation (1.1) -/

/-- **Equation (1.1).** For every smooth proper geometrically integral curve `C` over `ℚ`,
`gon_ℚ(C)/2 ≤ δ(C) ≤ gon_ℚ(C)`. -/
def Equation11 : Prop :=
  ∀ {C : Scheme.{0}} (f : C ⟶ Spec (.of ℚ)) [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyIntegral f],
    (gonality f : ℚ) / 2 ≤ minimumDensityDegree f ∧ minimumDensityDegree f ≤ gonality f

/-! ## Theorem 1.1 -/

noncomputable section Reduction

variable (p : ℕ) [Fact p.Prime]

/-- The kernel of `ℤ → ℤ/pℤ` is a prime ideal. -/
instance isPrime_ker_castHom : (RingHom.ker (Int.castRingHom (ZMod p))).IsPrime :=
  RingHom.ker_isPrime _

/-- The localization `ℤ_(p)`. -/
abbrev Zp : Type := Localization.AtPrime (RingHom.ker (Int.castRingHom (ZMod p)))

/-- The residue field `𝔽_p` of `ℤ_(p)`. -/
abbrev Fp : Type := IsLocalRing.ResidueField (Zp p)

/-- An algebraic closure of `𝔽_p`. -/
abbrev Fpbar : Type := AlgebraicClosure (Fp p)

variable {p} {X : Scheme.{0}}

/-- The special fibre `C₀ = X ×_{ℤ_(p)} 𝔽_p` of `f : X → Spec ℤ_(p)` (the first factor of the base
map is the identity of `Spec 𝔽_p`). -/
abbrev specialFibre (f : X ⟶ Spec (.of (Zp p))) : Scheme.{0} :=
  pullback (Spec.algebraMap (Fp p) (Fp p) ≫ Spec.algebraMap (Zp p) (Fp p)) f

/-- The structure morphism of the special fibre over `𝔽_p`. -/
abbrev specialFibre.toSpec (f : X ⟶ Spec (.of (Zp p))) : specialFibre f ⟶ Spec (.of (Fp p)) :=
  pullback.fst _ _

/-- The geometric special fibre `C₀ ×_{𝔽_p} 𝔽̄_p`. -/
abbrev geometricSpecialFibre (f : X ⟶ Spec (.of (Zp p))) : Scheme.{0} :=
  pullback (specialFibre.toSpec f) (Spec.algebraMap (Fp p) (Fpbar p))

/-- The structure morphism of the geometric special fibre over `𝔽̄_p`. -/
abbrev geometricSpecialFibre.toSpec (f : X ⟶ Spec (.of (Zp p))) :
    geometricSpecialFibre f ⟶ Spec (.of (Fpbar p)) :=
  pullback.snd _ _

/-- The generic fibre `X ×_{ℤ_(p)} ℚ` with its structure morphism over `ℚ`. -/
abbrev genericFibre.toSpec (f : X ⟶ Spec (.of (Zp p))) :
    pullback (Spec.algebraMap (Zp p) ℚ) f ⟶ Spec (.of ℚ) :=
  pullback.fst _ _

end Reduction

/-- **Theorem 1.1.** Let `C` be a curve over `ℚ` with good reduction at `p`, that is, the generic
fibre of a smooth proper geometrically integral curve `X` over `ℤ_(p)`, and let `C₀` be the special
fibre. Let `e ≥ 1`, let `Φ` be the base change to `𝔽̄_p` of the `e`-th power of the absolute
Frobenius of `C₀` (characterized by its two projections; `hp` says that `p = 0` on `C₀`), and let
`τ` be an automorphism of `C₀ ×_{𝔽_p} 𝔽̄_p` over `𝔽̄_p`. If `Φ(x) = τ(x)` for all `x` in a finite
set `T` of `𝔽̄_p`-points, then `δ(C) ≥ #T / (√(p^e) + 1)²`. -/
def Theorem11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {X : Scheme.{0}} (f : X ⟶ Spec (.of (Zp p))) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f] (e : ℕ), 0 < e →
    ∀ (hp : ((p : ℕ) : Γ(specialFibre f, ⊤)) = 0)
      (Φ : geometricSpecialFibre f ⟶ geometricSpecialFibre f),
      Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (specialFibre f).iterateFrobenius p hp e →
      Φ ≫ geometricSpecialFibre.toSpec f = geometricSpecialFibre.toSpec f →
    ∀ (T : Finset {x : Spec (.of (Fpbar p)) ⟶ geometricSpecialFibre f //
        x ≫ geometricSpecialFibre.toSpec f = 𝟙 _})
      (τ : geometricSpecialFibre f ≅ geometricSpecialFibre f),
      τ.hom ≫ geometricSpecialFibre.toSpec f = geometricSpecialFibre.toSpec f →
      (∀ x ∈ T, x.val ≫ τ.hom = x.val ≫ Φ) →
      (T.card : ℝ) / (Real.sqrt (p ^ e : ℕ) + 1) ^ 2 ≤ minimumDensityDegree (genericFibre.toSpec f)

/-- The conditions on `hp` and `Φ` in `Theorem11` can be met. -/
def Theorem11Frobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {X : Scheme.{0}} (f : X ⟶ Spec (.of (Zp p))) (e : ℕ),
    ∃ (hp : ((p : ℕ) : Γ(specialFibre f, ⊤)) = 0)
      (Φ : geometricSpecialFibre f ⟶ geometricSpecialFibre f),
      Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (specialFibre f).iterateFrobenius p hp e ∧
      Φ ≫ geometricSpecialFibre.toSpec f = geometricSpecialFibre.toSpec f

/-! ## Theorem 1.2 -/

/-- `D_Γ`, the index of the image of `Γ` in `PSL₂(ℤ)`. -/
noncomputable def index (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).index

/-- The compact Riemann surface `X_Γ = Γ \ ℍ*` (Tau Ceti's compactified quotient). -/
abbrev analyticCurve (Γ : Subgroup SL(2, ℤ)) := (Γ.map sl2zToPSL2R).CompactifiedQuotient

/-- **Theorem 1.2** over `ℂ`. Let `Γ` be a congruence subgroup containing `Γ(N)` and let `ℓ ∤ N`
be a prime. Then `gon_ℂ X_Γ ≥ (ℓ - 1) D_Γ / (12 (ℓ² + 1))`; here `gon_ℂ X_Γ` is the gonality of
the field of meromorphic functions on `X_Γ`. -/
def Theorem12 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) (N ℓ : ℕ), CongruenceSubgroup.Gamma N ≤ Γ → 0 < N → ℓ.Prime →
    ¬ ℓ ∣ N →
    ((ℓ : ℚ) - 1) / (12 * ((ℓ : ℚ) ^ 2 + 1)) * index Γ ≤
      TauCeti.gonality ℂ (TauCeti.RiemannSurface.MeromorphicFunction (analyticCurve Γ))

/-- **Theorem 1.2**, last sentence: if `6 ∤ N` then `gon_ℂ X_Γ ≥ D_Γ / 60`. -/
def Theorem12Sixty : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) (N : ℕ), CongruenceSubgroup.Gamma N ≤ Γ → 0 < N → ¬ 6 ∣ N →
    (index Γ : ℚ) / 60 ≤
      TauCeti.gonality ℂ (TauCeti.RiemannSurface.MeromorphicFunction (analyticCurve Γ))

/-! ## The modular curves `Y₁(N)` and `X₁(N)` over `ℚ` -/

/-- The modular curve `Y₁(N)` over `ℚ`: the base of Tau Ceti's universal elliptic curve with a
point of exact order `N` over `Spec ℚ` (`EllObj.yOne`), a fine moduli scheme for `N ≥ 4`. -/
noncomputable abbrev Y1 (N : ℕ) [NeZero N] : Scheme.{0} :=
  (EllObj.yOne (Spec (.of ℚ)) N).base

/-- The structure morphism of `Y₁(N)` over `ℚ`. -/
noncomputable abbrev Y1.toSpec (N : ℕ) [NeZero N] : Y1 N ⟶ Spec (.of ℚ) :=
  (EllObj.yOne (Spec (.of ℚ)) N).structureMap

/-- The `j`-invariant of the universal elliptic curve over `Y₁(N)`. -/
noncomputable def Y1.j (N : ℕ) [NeZero N] : Γ(Y1 N, ⊤) :=
  EllipticCurveGeom.j (EllObj.yOne (Spec (.of ℚ)) N).curve

/-- The `j`-invariant of the elliptic curve corresponding to a point of `Y₁(N)` with values in a
field `K`. -/
noncomputable def Y1.jValue {K : Type} [Field K] {N : ℕ} [NeZero N]
    (f : Spec (.of K) ⟶ Y1 N) : K :=
  (Scheme.ΓSpecIso (.of K)).hom (f.appTop (Y1.j N))

/-- `X₁(N)` exists: some smooth proper geometrically integral curve over `ℚ` contains `Y₁(N)` as
an open subscheme. Any two such curves are isomorphic, so the statements below, which are made
for every such curve, are statements about `X₁(N)`. -/
def ExistsX1 : Prop :=
  ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∃ (X : Scheme.{0}) (s : X ⟶ Spec (.of ℚ)) (i : Y1 N ⟶ X),
    IsProper s ∧ SmoothOfRelativeDimension 1 s ∧ GeometricallyIntegral s ∧ IsOpenImmersion i ∧
      i ≫ s = Y1.toSpec N

/-! ## Theorem 1.3 a) -/

/-- **Theorem 1.3 a).** Let `N ≥ 5` and let `ℓ ∤ N` be a prime. Then
`δ(X₁(N)) ≥ (ℓ - 1) D_N / (12 (ℓ + 1)²)`, where `D_N = D_{Γ₁(N)}`. -/
def Theorem13a : Prop :=
  ∀ (N ℓ : ℕ) [NeZero N], 5 ≤ N → ℓ.Prime → ¬ ℓ ∣ N →
    ∀ {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [IsProper s] [SmoothOfRelativeDimension 1 s]
      [GeometricallyIntegral s] (i : Y1 N ⟶ X) [IsOpenImmersion i], i ≫ s = Y1.toSpec N →
      ((ℓ : ℚ) - 1) * index (CongruenceSubgroup.Gamma1 N) / (12 * ((ℓ : ℚ) + 1) ^ 2) ≤
        minimumDensityDegree s

/-! ## Corollary 4.5 -/

section Corollary45

attribute [local instance] Classical.decEq

/-- The `j`-invariants, in a field `Ω` of characteristic `0`, of the elliptic curves `E` over subfields
`K` of `Ω` of degree `d` over `ℚ` with a point `P ∈ E(K)` of order `p`. -/
def torsionJValues (Ω : Type) [Field Ω] [CharZero Ω] (d p : ℕ) : Set Ω :=
  {j | ∃ K : IntermediateField ℚ Ω, Module.finrank ℚ K = d ∧
    ∃ (E : WeierstrassCurve K) (_ : E.IsElliptic) (P : E.toAffine.Point),
      addOrderOf P = p ∧ (E.j : Ω) = j}

end Corollary45

/-- **Corollary 4.5.** If there are infinitely many elliptic curves with pairwise distinct
`j`-invariants over number fields of degree `d` with a point of prime order `p` over that field,
then `p² - 1 ≤ 192 d` (the number fields taken inside a common field `Ω`, for example `ℚ̄`). -/
def Corollary45 : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] (d p : ℕ), 0 < d → p.Prime →
    (torsionJValues Ω d p).Infinite → p ^ 2 - 1 ≤ 192 * d

/-! ## Theorem 1.4 -/

/-- A morphism `Y₁(N) → Y₁(M)` of universal elliptic curves classifying `(E, (N/M) • P)`. It
exists and is unique when `M ∣ N` and `M ≥ 4` (`ExistsForget`); for `M = 37` it is the forgetful
map `X₁(N) → X₁(37)` restricted to `Y₁(N)`. -/
def IsForget {N M : ℕ} [NeZero N] [NeZero M]
    (k : EllObj.yOne (Spec (.of ℚ)) N ⟶ EllObj.yOne (Spec (.of ℚ)) M) : Prop :=
  EllipticCurveGeom.pointsPullback k.isPullback k.zero_total EllObj.yOnePoint =
    EllObj.yOnePoint ^ (N / M)

/-- The forgetful maps exist. -/
def ExistsForget : Prop :=
  ∀ (N M : ℕ) [NeZero N] [NeZero M], M ∣ N → 4 ≤ M →
    ∃ k : EllObj.yOne (Spec (.of ℚ)) N ⟶ EllObj.yOne (Spec (.of ℚ)) M, IsForget k

/-- **Theorem 1.4**, for every point `x` of degree `6` on `X₁(37)`. Let `N` be divisible by `37`
and not by `30`. Then every point of `X₁(N)` lying over `x` is sporadic. (Points of degree `6` on
`X₁(37)` and the points above them are not cusps, so they lie on `Y₁(37)` and `Y₁(N)`.) -/
def Theorem14 : Prop :=
  ∀ (N : ℕ) [NeZero N], 37 ∣ N → ¬ 30 ∣ N →
    ∀ (k : EllObj.yOne (Spec (.of ℚ)) N ⟶ EllObj.yOne (Spec (.of ℚ)) 37), IsForget k →
    ∀ (x : Y1 37), IsClosed ({x} : Set (Y1 37)) → (Y1.toSpec 37).residueDegree x = 6 →
    ∀ (y : Y1 N), k.base y = x →
    ∀ {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [IsProper s] [SmoothOfRelativeDimension 1 s]
      [GeometricallyIntegral s] (i : Y1 N ⟶ X) [IsOpenImmersion i], i ≫ s = Y1.toSpec N →
      IsSporadic s (i y)

/-- There is a point `x` of degree `6` on `X₁(37)` with `j(x) = -9317` (van Hoeij's point): a closed
point of `Y₁(37)` of degree `6` with a `ℚ̄`-point over it whose `j`-invariant is `-9317`. -/
def ExistsSexticPoint : Prop :=
  ∃ x : Y1 37, IsClosed ({x} : Set (Y1 37)) ∧ (Y1.toSpec 37).residueDegree x = 6 ∧
    ∃ f : Spec (.of (AlgebraicClosure ℚ)) ⟶ Y1 37, f (IsLocalRing.closedPoint _) = x ∧
      Y1.jValue f = -9317

/-- An elliptic curve with `j = -9317` over an algebraic extension of `ℚ` has no complex
multiplication over a separable closure. -/
def NonCM9317 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (W : WeierstrassCurve K)
    [W.IsElliptic], W.j = -9317 → ¬ W.HasGeometricCM

/-! ## Theorem 1.5 -/

/-- The elliptic curve 1225.b2: `y² + xy + y = x³ + x² - 8x + 6`, with `j = -9317`. -/
def curve1225b2 : WeierstrassCurve ℚ := ⟨1, 1, 1, -8, 6⟩

/-- `a` is the `j`-invariant of an elliptic curve over `ℚ̄` isogenous to 1225.b2. -/
def IsIn1225b2IsogenyClass (a : AlgebraicClosure ℚ) : Prop :=
  ∃ (V : WeierstrassCurve (AlgebraicClosure ℚ)) (_ : V.IsElliptic), V.j = a ∧
    Nonempty (TauCeti.Isogeny (curve1225b2.map (algebraMap ℚ (AlgebraicClosure ℚ))).toAffine
      V.toAffine)

/-- **Theorem 1.5.** The `ℚ̄`-isogeny class of 1225.b2 contains infinitely many elliptic curves
with pairwise distinct `j`-invariants which give sporadic points on the curves `X₁(37·2^k)`,
`k ≥ 1`: for every `n` there is a `ℚ̄`-point of `Y₁(37·2^(n+1))` with `j`-invariant `a n` whose
image is a sporadic point of `X₁(37·2^(n+1))`. -/
def Theorem15 : Prop :=
  ∃ a : ℕ → AlgebraicClosure ℚ, Function.Injective a ∧ (∀ n, IsIn1225b2IsogenyClass (a n)) ∧
    ∀ n, ∃ f : Spec (.of (AlgebraicClosure ℚ)) ⟶ Y1 (37 * 2 ^ (n + 1)), Y1.jValue f = a n ∧
      ∀ {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [IsProper s] [SmoothOfRelativeDimension 1 s]
        [GeometricallyIntegral s] (i : Y1 (37 * 2 ^ (n + 1)) ⟶ X) [IsOpenImmersion i],
        i ≫ s = Y1.toSpec _ → IsSporadic s (i (f (IsLocalRing.closedPoint _)))

/-! ## The gonality of `X₁(25n)` -/

/-- **Introduction, after Theorem 1.2.** For `n ≥ 1` with `6 ∤ n`,
`gon_ℚ X₁(25n) = gon_ℂ X₁(25n) = D_{25n} / 60`. -/
def Gonality25 : Prop :=
  ∀ (n : ℕ) [NeZero n], ¬ 6 ∣ n →
    (∀ {X : Scheme.{0}} (s : X ⟶ Spec (.of ℚ)) [IsProper s] [SmoothOfRelativeDimension 1 s]
      [GeometricallyIntegral s] (i : Y1 (25 * n) ⟶ X) [IsOpenImmersion i],
      i ≫ s = Y1.toSpec _ →
        (gonality s : ℚ) = index (CongruenceSubgroup.Gamma1 (25 * n)) / 60) ∧
    (TauCeti.gonality ℂ (TauCeti.RiemannSurface.MeromorphicFunction
        (analyticCurve (CongruenceSubgroup.Gamma1 (25 * n)))) : ℚ) =
      index (CongruenceSubgroup.Gamma1 (25 * n)) / 60


/-! ## Theorems -/

theorem equation11 : Equation11 := by
  sorry

theorem theorem12 : Theorem12 := by
  sorry

theorem theorem12Sixty : Theorem12Sixty := by
  sorry

theorem theorem13a : Theorem13a := by
  sorry

theorem existsX1 : ExistsX1 := by
  sorry

theorem nonCM9317 : NonCM9317 := by
  sorry

theorem theorem11 : Theorem11 := by
  sorry

theorem theorem11Frobenius : Theorem11Frobenius := by
  sorry

theorem existsForget : ExistsForget := by
  sorry

theorem theorem14 : Theorem14 := by
  sorry

theorem existsSexticPoint : ExistsSexticPoint := by
  sorry

theorem theorem15 : Theorem15 := by
  sorry

theorem gonality25 : Gonality25 := by
  sorry

theorem corollary45 : Corollary45 := by
  sorry

end GonalityDelta
