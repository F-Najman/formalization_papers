"""Write Challenge.lean from src/PaperStatement.lean and the theorem names of src/PaperMain.lean.

Usage, from the project root:  python3 scripts/make_challenge.py [--check]

Challenge.lean is src/PaperStatement.lean with another module docstring, followed by one
theorem per proposition, stated with `sorry`, with the names under which src/PaperMain.lean
proves them. With --check, exit with status 1 if Challenge.lean is not up to date.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
statement = (ROOT / "src" / "PaperStatement.lean").read_text()
proofs = (ROOT / "src" / "PaperMain.lean").read_text()

DOC = '''/-!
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
-/'''

start = statement.index("/-!")
end = statement.index("-/", start) + 2
body = statement[:start] + DOC + statement[end:]

pairs = re.findall(r"^theorem (\w+) : (\w+) :=", proofs, re.M)
if not pairs:
    sys.exit("no theorems found in src/PaperMain.lean")
theorems = "\n/-! ## Theorems -/\n\n" + "".join(
    f"theorem {name} : {prop} := by\n  sorry\n\n" for name, prop in pairs)
closing = "end GonalityDelta\n"
if not body.endswith(closing):
    sys.exit("src/PaperStatement.lean does not end with `end GonalityDelta`")
challenge = body[: -len(closing)] + theorems + closing

target = ROOT / "Challenge.lean"
if "--check" in sys.argv[1:]:
    if not target.is_file() or target.read_text() != challenge:
        sys.exit("Challenge.lean is not up to date; run python3 scripts/make_challenge.py")
    print(f"Challenge.lean is up to date ({len(pairs)} theorems).")
else:
    target.write_text(challenge)
    print(f"Wrote Challenge.lean ({len(pairs)} theorems, {challenge.count(chr(10))} lines).")
    print("theorem_names: " + ", ".join(f"GonalityDelta.{name}" for name, _ in pairs))
