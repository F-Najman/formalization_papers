# Lower bounds for the gonality and the minimum density degree of modular curves, in Lean 4

A Lean 4 formalization, with Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti), of

> F. Najman, *Lower bounds for the gonality and the minimum density degree of modular curves*,
> [hexagon:2611.01082v1](https://hexagonmath.org/2611.01082v1).

* [`Challenge.lean`](Challenge.lean) states equation (1.1), Theorems 1.1, 1.2 (over ℂ), 1.3 a), 1.4 and 1.5,
  Corollary 4.5 and the gonality of X₁(25n), with `sorry`, over Mathlib and Tau Ceti: 14 theorems in 368 lines,
  together with every definition they use. [Comparator](https://github.com/leanprover/comparator) checks that the
  library proves exactly these statements about exactly these definitions, using only the axioms `propext`,
  `Classical.choice` and `Quot.sound`. Here the comparison and the axiom check passed and three other proof checkers
  accepted the proofs, but Lean's default kernel ran out of memory, so Comparator has not given its final verdict
  (see *Comparator run* below).
* The library also proves Theorem 1.2 in characteristic ℓ, Theorem 1.3 b), all the other numbered results of
  Sections 3–7 (Lemma 4.2 with part of the library NYLL, see [`nyll/`](nyll)), and the remarks, except the claims
  listed under *Not included*, with its own definitions in the statements (not compared).
  [`Audit.lean`](Audit.lean) prints the axioms of 655 declarations: all are `propext`, `Classical.choice` and
  `Quot.sound`.
* No `sorry`. About 252,000 lines of Lean in 1,753 modules, plus 54 modules of the formalization of
  [arXiv:2611.35699](https://arxiv.org/abs/2611.35699) and 1,273 modules (about 458,000 lines) of NYLL, ported to
  this Lean and Mathlib. Lean v4.37.0-rc1, Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Tau Ceti `0f7badd622bda95ada899548faae284fd15f0cde` (pinned in
  [`lake-manifest.json`](lake-manifest.json)).

The Lean code of the library was written by OpenAI's GPT-6.2 Astra and GPT-6.2 Sol (in Codex) between 29 November
and 2 December 2026, at the author's request. The Lake project, the Comparator challenge
([`src/PaperStatement.lean`](src/PaperStatement.lean), [`src/PaperBridge.lean`](src/PaperBridge.lean),
[`src/PaperMain.lean`](src/PaperMain.lean), `Challenge.lean`, `Solution.lean`), the audit, this README and the Palomar
metadata ([`formalization.yaml`](formalization.yaml)) were added afterwards with Claude Code (Claude Opus 5.5).
Lemma 4.2, with Codex's port of NYLL, was added to the project on 6 December 2026.

## Results

### Compared by Comparator

The statements are the propositions of [`src/PaperStatement.lean`](src/PaperStatement.lean), copied into
`Challenge.lean`; the theorems of [`src/PaperMain.lean`](src/PaperMain.lean) prove them from the library.

| paper | statement | theorem | library result used | in words |
|---|---|---|---|---|
| (1.1) | `Equation11` | `equation11` | `Paper63.equation11` | `gon_ℚ C / 2 ≤ δ(C) ≤ gon_ℚ C` for every smooth proper geometrically integral curve `C` over ℚ |
| Theorem 1.1 | `Theorem11` | `theorem11` | `Paper63.theorem11_densityDegree` | `δ(C) ≥ #T / (√q + 1)²` for the generic fibre `C` of a smooth proper geometrically integral curve over ℤ₍ₚ₎ and a finite set `T` of points of the geometric special fibre where `Φ^e` agrees with an automorphism |
| | `Theorem11Frobenius` | `theorem11Frobenius` | `Theorem11.primeFrobenius` | the base-changed Frobenius `Φ^e` of `Theorem11` exists |
| Theorem 1.2 over ℂ | `Theorem12` | `theorem12` | `Paper63.analytic_gonality_bound` | `gon_ℂ X_Γ ≥ (ℓ − 1) D_Γ / (12 (ℓ² + 1))` for every congruence subgroup `Γ ⊇ Γ(N)` and prime `ℓ ∤ N` |
| | `Theorem12Sixty` | `theorem12Sixty` | `Paper63.analytic_gonality_div_sixty` | `gon_ℂ X_Γ ≥ D_Γ / 60` if `6 ∤ N` |
| Theorem 1.3 a) | `Theorem13a` | `theorem13a` | `Theorem13.theorem13a` | `δ(X₁(N)) ≥ (ℓ − 1) D_N / (12 (ℓ + 1)²)` for `N ≥ 5` and primes `ℓ ∤ N` |
| | `ExistsX1` | `existsX1` | `SectionFive.GoodPrime.generic_good` | for `N ≥ 4` some smooth proper geometrically integral curve over ℚ contains `Y₁(N)` |
| Theorem 1.4 | `Theorem14` | `theorem14` | `SectionFive.theorem14` | for every point `x` of degree 6 on `X₁(37)` (not only the one with `j = −9317`) and every `N` with `37 ∣ N`, `30 ∤ N`: every point of `X₁(N)` over `x` is sporadic |
| | `ExistsForget` | `existsForget` | `SectionFiveForgetfulOpen.forgetfulFamily` | the forgetful maps `Y₁(N) → Y₁(M)` exist |
| | `ExistsSexticPoint` | `existsSexticPoint` | `XOne37Sextic.modularPoint` | `X₁(37)` has a point of degree 6 with `j = −9317` (van Hoeij's point) |
| | `NonCM9317` | `nonCM9317` | `SectionFive.nonCM_of_j_eq_neg9317` | elliptic curves with `j = −9317` over algebraic extensions of ℚ have no CM |
| Theorem 1.5 | `Theorem15` | `theorem15` | `NajmanSupersingular.YOneModel.theorem15_sporadic` | an injective sequence of `j`-invariants in the `ℚ̄`-isogeny class of 1225.b2, the `n`-th of which is the `j`-invariant of a sporadic point of `X₁(37 · 2ⁿ⁺¹)` |
| Corollary 4.5 | `Corollary45` | `corollary45` | `SectionFour.corollary45` | infinitely many distinct `j`-invariants of elliptic curves with a point of prime order `p` over number fields of degree `d` force `p² − 1 ≤ 192 d` |
| Introduction, Remark 3.5 | `Gonality25` | `gonality25` | `Paper63.gonality_25_mul` | `gon_ℚ X₁(25n) = gon_ℂ X₁(25n) = D₂₅ₙ / 60` if `6 ∤ n` |

All names are in the namespace `GonalityDelta`. The objects of the statements, defined in `Challenge.lean` from those of
Mathlib and Tau Ceti:

* `δ(C)` (`minimumDensityDegree`) is the least positive `d` such that `C` has infinitely many closed points whose
  residue field has degree `d` (`0` if there is none); `gon_k C` (`gonality`) is Tau Ceti's `TauCeti.gonality` of
  the function field, the least `[k(C) : k(t)]`; a closed point `x` is sporadic (`IsSporadic`) if there are only
  finitely many closed points of degree at most `deg x`.
* `D_Γ` (`index`) is the index of the image of `Γ` in `PSL₂(ℤ)`, and `D_N` is `D_{Γ₁(N)}`.
* `Y₁(N)` (`Y1`) is the base of Tau Ceti's universal elliptic curve with a point of exact order `N` over `Spec ℚ`
  (`EllObj.yOne`), a fine moduli scheme for `N ≥ 4`. The statements about `X₁(N)` are made for **every** smooth
  proper geometrically integral curve over ℚ containing `Y₁(N)` as an open subscheme over ℚ. Any two such curves are
  isomorphic, so these are statements about `X₁(N)`; `ExistsX1` shows that there is one. Points of degree 6 on
  `X₁(37)`, and the points of `X₁(N)` over them, are not cusps (the cusps of `X₁(37)` have degree 1 or 18), so in
  `Theorem14` they are points of `Y₁(37)` and `Y₁(N)`.
* The forgetful map `Y₁(N) → Y₁(37)` in `Theorem14` is any morphism of universal elliptic curves pulling the
  universal point back to `(N/37) P` (`IsForget`); by Tau Ceti's universal property there is exactly one, and
  `ExistsForget` shows it exists.
* `X_Γ` over ℂ (`analyticCurve`) is Tau Ceti's compactified quotient of the upper half plane by the image of `Γ` in
  `PSL₂(ℝ)`, and `gon_ℂ X_Γ` is the gonality of its field of meromorphic functions.
* In `Theorem11`, a curve with good reduction at `p` is given by its smooth proper model `X` over ℤ₍ₚ₎ (the
  localization of ℤ at `(p)`); `Φ^e` is characterized by its two projections (base change of the `e`-th power of the
  absolute Frobenius of the special fibre), and `Theorem11Frobenius` shows that it exists.
* In `Theorem15`, the `j`-invariants lie in `AlgebraicClosure ℚ`: for each `n` a `ℚ̄`-point of `Y₁(37 · 2ⁿ⁺¹)` with
  the `n`-th `j`-invariant lies over a closed point that is sporadic on every curve containing `Y₁(37 · 2ⁿ⁺¹)`.
  1225.b2 is `y² + xy + y = x³ + x² − 8x + 6`, and an isogeny is Tau Ceti's `TauCeti.Isogeny`.
* In `Corollary45`, the number fields of degree `d` are subfields of a common field of characteristic 0 (for example
  `ℚ̄`).

The definitions and theorems of Mathlib and Tau Ceti used by the statements are trusted.

### Formalized in the library, not compared

These results are proved in the library, in Codex's own terms; see the files and `Audit.lean`. The descriptions in
Codex's documentation of the formalization were checked against the files, not reviewed in detail.

| paper | main files |
|---|---|
| Theorem 1.2 in characteristic ℓ | [`Theorem12GeometricReduction.lean`](src/Theorem12GeometricReduction.lean) (`Theorem12.theorem12_geometricReduction`: the quotient of a component of `X(M)` over `𝔽̄_ℓ` by `Γ`), [`Theorem12.lean`](src/Theorem12.lean) |
| Theorem 1.2, `D_Γ/78` and `D_Γ/100` | [`Paper63GonalityBounds.lean`](src/Paper63GonalityBounds.lean) |
| Theorem 1.3 b) | [`Theorem13.lean`](src/Theorem13.lean) (`Theorem13.theorem13b`, on a smooth proper model of `X_G` over ℚ constructed in [`Theorem13bAllLevels.lean`](src/Theorem13bAllLevels.lean)) |
| Lemma 3.1, Lemma 3.2, Corollary 3.3 | [`Paper63AgreementGonality.lean`](src/Paper63AgreementGonality.lean), [`Paper63Standalone32.lean`](src/Paper63Standalone32.lean), [`Paper63GonalityChain.lean`](src/Paper63GonalityChain.lean) |
| Lemma 3.4 | [`Paper63RetainedCanonicalLemma34.lean`](src/Paper63RetainedCanonicalLemma34.lean), [`Paper63Standalone34Points.lean`](src/Paper63Standalone34Points.lean) |
| Remark 3.5, Remark 3.6 | [`Remark35ComplexSharp.lean`](src/Remark35ComplexSharp.lean), [`SectionThreeRemark35.lean`](src/SectionThreeRemark35.lean), [`Paper63GonalityExamples.lean`](src/Paper63GonalityExamples.lean), [`SectionThreeRemark36Bounds.lean`](src/SectionThreeRemark36Bounds.lean) |
| Lemma 4.1, Lemma 4.3 | [`Paper63Standalone41.lean`](src/Paper63Standalone41.lean), [`Paper63Standalone43ProjectivityEndpoint.lean`](src/Paper63Standalone43ProjectivityEndpoint.lean) |
| Remark 4.4 | [`Remark44Density.lean`](src/Remark44Density.lean), [`SectionFourRemark44.lean`](src/SectionFourRemark44.lean) |
| Proposition 5.1, Remark 5.2 | [`SectionFiveProposition51.lean`](src/SectionFiveProposition51.lean), [`SectionFiveRemark52.lean`](src/SectionFiveRemark52.lean) |
| Remark 6.1 | [`SectionSixRemark61.lean`](src/SectionSixRemark61.lean), [`Remark61AuxiliaryOdd.lean`](src/Remark61AuxiliaryOdd.lean) |
| Lemma 7.1 | [`Paper63Standalone71.lean`](src/Paper63Standalone71.lean), [`Paper63IgusaDeckCompatibility.lean`](src/Paper63IgusaDeckCompatibility.lean) |
| Lemma 7.2 | [`IgusaPrescribedPairing.lean`](src/IgusaPrescribedPairing.lean), [`IgusaPrincipalMassEichler.lean`](src/IgusaPrincipalMassEichler.lean) |
| Lemma 7.3, Corollary 7.4 | [`IgusaProperTameDescent.lean`](src/IgusaProperTameDescent.lean), [`IgusaAllTameDescent.lean`](src/IgusaAllTameDescent.lean) |
| Theorem 7.5 | [`IgusaAllTameTheorem75.lean`](src/IgusaAllTameTheorem75.lean) |
| Proposition 7.6 | [`IgusaProposition76AllTame.lean`](src/IgusaProposition76AllTame.lean) |
| Lemma 4.2 | [`Paper63Lemma42.lean`](src/Paper63Lemma42.lean) (`Lemma42.paper63_lemma42`, and `Lemma42.lemma42_dvr` over any DVR with perfect fraction and residue fields), [`Lemma42Arithmetic.lean`](src/Lemma42Arithmetic.lean), [`Lemma42SubvarietyModel.lean`](src/Lemma42SubvarietyModel.lean); it uses the Néron–Ogg–Shafarevich criterion and the relative group laws of NYLL ([`nyll/`](nyll)) |
| Remark 7.7 | [`IgusaFiveGonality.lean`](src/IgusaFiveGonality.lean), [`IgusaArithmeticAllConstants.lean`](src/IgusaArithmeticAllConstants.lean), [`IgusaPureGonalityAll.lean`](src/IgusaPureGonalityAll.lean), [`IgusaSchweizerAll.lean`](src/IgusaSchweizerAll.lean) |

### Not included

* **Remark 6.1**: the library proves `deg x' ≤ p² deg x` for the first lift, and separately that the degrees are odd
  when `p` and `deg x` are odd; the divisibility of `p² deg x` by `deg x'` stated in the remark is not formalized.
  The odd degrees in the conclusion of Bourdon–Najman, Proposition 8.1, are proved when `N` has an odd prime factor,
  or when the elliptic curve has a point of odd prime order over an extension of odd degree; for `N` a power of 2 the
  cited proof uses a result about ℚ-curves, and this case is open.
* **Section 3**: the identification, for `X_Γ` of genus at least 1, of the quotient of `X(N)` over `𝔽̄_ℓ` by `Γ` (the
  reduction of `X_Γ` modulo `ℓ` in Theorem 1.2) with the special fibre of the smooth model is not formalized.
* 166 further modules of Codex's output (working files and alternative routes, two of them with `sorry`) are not
  included.

## Comparator run

On 2 December 2026, on the 32-thread workstation where the formalization was written,
`lake comparator --config comparator.json --inadvisably-no-sandbox` was run without the sandbox, because bubblewrap
is not installed there. The statement comparison and the axiom check passed: `Solution.lean` proves the 14 theorems
of `Challenge.lean`, about the same definitions, with only `propext`, `Classical.choice` and `Quot.sound`. The
solution was exported, with everything it depends on, to a single file (3.5 GB, 215,928 declarations) for the proof
checkers ("kernels"). Three of them were run on that file in a second invocation (`external_kernels`,
`--challenge-from-export`, `--solution-from-export`):

| kernel | result | time |
|---|---|---|
| con-leche | accepted all 215,928 declarations | 31 seconds (32 workers) |
| con-ron | accepted all 215,928 declarations | about 10 minutes |
| nanoda | accepted | about 7 minutes |
| Lean default kernel (`leanchecker --from-export`) | no verdict: stopped by the out-of-memory killer at the memory limit of the run, 200 GiB | about 3 h 25 min |

The final verdict of Comparator requires Lean's default kernel, so Comparator has **not** given its final verdict. On
the export of the formalization of arXiv:2611.35699 (3.0 GB) the same kernel was stopped at a memory limit of 310 GiB.
Lean's own kernel did check every declaration when its module was compiled, module by module rather than from the
single file. In addition, `lake env leanchecker`, which re-checks the declarations of a module from its compiled file
with Lean's default kernel, accepted all 1,800 modules of `src/` and `Solution.lean` (2 December 2026, ten at a time,
about 23 minutes; at most 200 seconds for one module).

Lemma 4.2 and the modules of `nyll/` were added on 6 December 2026, after this run; the 14 compared theorems do not
use them. On that day `lake env leanchecker` accepted the 1,285 modules added (the 11 modules of Lemma 4.2,
`src/GonalityDensity.lean` and the 1,273 modules of `nyll/`; ten at a time, about 14 minutes; at most 180 seconds for
one module).

## Building and checking

From this directory, with [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                 # Mathlib's compiled files; Tau Ceti is compiled from source
lake build                         # about 30,100 jobs
lake env lean Audit.lean           # axioms of the 14 theorems and of 641 library results
lake env leanchecker PaperMain     # Lean's kernel re-checks one module from its compiled file
lake comparator --config comparator.json   # needs bubblewrap (bwrap) and over 200 GiB of memory, see above
```

Each compiler is capped at 20 GB (`weakLeanArgs` in [`lakefile.toml`](lakefile.toml)). On the workstation, with
Mathlib and most of Tau Ceti already compiled, `lake build` took about 20 minutes.

Scripts (Python 3, from this directory):

* `python3 scripts/make_challenge.py [--check]` writes `Challenge.lean` from `src/PaperStatement.lean` and the
  theorem names of `src/PaperMain.lean` (or checks that it is up to date).
* `python3 scripts/make_audit.py [--check]` writes `Audit.lean`, resolving the `#print axioms` lines of the
  modules imported by `src/GonalityDensity.lean` to full names; it needs the built project.

The files of `src/` that come from Codex are unchanged; [`codex-sources.sha256`](codex-sources.sha256) records them.

## Layout

```
Challenge.lean            the statements, with the definitions they use (generated)
Solution.lean             imports src/PaperMain.lean
comparator.json           the compared theorems
Audit.lean                #print axioms for 655 declarations (generated)
formalization.yaml        Palomar metadata
codex-sources.sha256      SHA-256 of the files copied from Codex's output
src/PaperStatement.lean   definitions and statements, over Mathlib and Tau Ceti (copied into Challenge.lean)
src/PaperBridge.lean      comparison of these definitions with those of the library
src/PaperMain.lean        proofs of the statements from the library
src/GonalityDensity.lean  imports every documented result of the library
src/*.lean                the library, written by Codex (flat module names, see below)
src/X1191/                54 modules of the formalization of arXiv:2611.35699
nyll/                     1,273 modules of NYLL, ported to this Lean and Mathlib (see nyll/README.md)
scripts/                  make_challenge.py, make_audit.py
```

The modules keep the flat names Codex gave them: Lean derives the names of clashing anonymous instances from the
first component of the module name, so a common prefix would make instances of different modules clash. The 54
modules in `src/X1191/` are copied from the directory
[`LeanFormalization`](https://github.com/F-Najman/X_1_p_modular_units/tree/main/LeanFormalization) of
F-Najman/X_1_p_modular_units, unchanged except `src/X1191/Paper63/SupersingularGonality.lean`, which there is a copy
of the module `SupersingularGonality` of this library and here imports it, as in Codex's own build.

## Code from other projects

All under Apache-2.0, like this repository. `src/StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineSpaceChartAlgebra.lean`
is copied from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) (the Stacks project in Lean) at
`f56a316ddf7a930906d88b78d6f9a2668cffd0cf`. The headers of `src/DensityCubeAffineProducts.lean`,
`src/DensityCubeCechLinear.lean`, `src/DensityCubeProductCech.lean` and `src/DensityMordellLangNumericalPolynomial.lean`
say that they are ports from AxiomMath/Stacks, that of `src/Theorem13RepresentableAut.lean` that it comes from
[AINTLIB](https://github.com/CBirkbeck/AINTLIB), and that of `src/DensityPicardGrauert.lean` that it comes from Tau Ceti.
The 1,273 modules in [`nyll/`](nyll) are from [NYLL](https://github.com/n-yamaguchi-0729/NYLL) at
`85d94d1c4ede2fc5ccd78348876dd22a290185e8`, with Codex's patch for this Mathlib; [`nyll/README.md`](nyll/README.md)
describes the patch, and NYLL's `LICENSE` and `NOTICE` are in that directory.

## License

Apache-2.0 (see [`LICENSE`](../LICENSE) at the root of this repository).
