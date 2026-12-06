# Part of NYLL, ported to this project's Lean and Mathlib

Codex's proof of Lemma 4.2 (`src/Paper63Lemma42.lean`) uses results on abelian varieties and relative group schemes
(among them the Néron–Ogg–Shafarevich criterion) from the Lean library
[NYLL](https://github.com/n-yamaguchi-0729/NYLL) of Naganori Yamaguchi, which is written for Lean 4.36. This directory
contains the 1,273 modules of NYLL that Lemma 4.2 needs, listed in [`closure.txt`](closure.txt), ported to Lean
v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the versions of this project.

* Source: NYLL at revision
  [`85d94d1c4ede2fc5ccd78348876dd22a290185e8`](https://github.com/n-yamaguchi-0729/NYLL/tree/85d94d1c4ede2fc5ccd78348876dd22a290185e8),
  Apache License 2.0 ([`LICENSE`](LICENSE) and [`NOTICE`](NOTICE) are NYLL's, copied unchanged). Each file keeps
  its own copyright and attribution header.
* Changes: the patch [`mathlib-4.37-mixed-compatibility.patch`](mathlib-4.37-mixed-compatibility.patch) (140 files;
  SHA-256 `d7a4d75cdc0886760f6ef6c33687d942250761dc85b3e0d3eecd6fe39d2499fb`), written in Codex as part of the
  formalization. It changes 463 lines: almost all of them rename NYLL declarations whose names clash with
  declarations used together with them here (with the suffix `_nyll`, or `functionFieldMap` to
  `nyllFunctionFieldMap`), and three update Mathlib lemma names (`Matrix.finrank_span_range_col`,
  `Matrix.finrank_range_mulVecLin`, `Matrix.finrank_span_range_row`). Nothing else is changed.
* To reproduce this directory: fetch NYLL at the revision above, apply the patch with `git apply`, and copy the
  modules listed in `closure.txt`. This was checked on 6 December 2026: the result agrees file by file with this
  directory.
* The modules are compiled by Lake as the library `Nyll` (see `../lakefile.toml`) with NYLL's option
  `autoImplicit = false`.
