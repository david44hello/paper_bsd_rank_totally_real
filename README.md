# The Birch and Swinnerton-Dyer Rank Conjecture Proven Over Every Totally Real Field

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 21, 2026, 13:31 UTC; Lean 4 files added, mathematics unchanged since `v1`; first version December 21, 2026, 10:01 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25490669](https://doi.org/10.5281/zenodo.25490669) · [Latest version (Zenodo): 10.5281/zenodo.25482805](https://doi.org/10.5281/zenodo.25482805)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps)

[Read the `v2` paper](bsd_rank_totally_real_v2.pdf) · [`v2` LaTeX source](bsd_rank_totally_real_v2.tex)

## Abstract

We prove the Birch and Swinnerton-Dyer rank equality for every elliptic curve over every totally real number field. For a curve defined over such a field the equality persists over every intermediate field of a finite abelian extension of a totally real overfield, including nonnormal fields of mixed signature. For a Galois extension of this kind we prove the Birch–Swinnerton-Dyer–Deligne–Gross multiplicity formula for each Artin character with rational real part. We also treat curves over imaginary quadratic fields and their multiquadratic base changes, and curves over CM fields with totally real j-invariant different from 0 and 1728. The proof descends Chandler's rank theorem for modular elliptic curves using potential modularity and cyclic induction. A decomposition of permutation representations into inductions of quadratic characters handles the nonreal fields. The result concerns the order of vanishing alone.

## Lean 4 Verification Scope

Lean 4 source: [`lean/`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v2/lean) (Lean `v4.35.0`, Mathlib `v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`, `28` compared statements):
- **16 of 28** checked statements are proved unconditionally (`14` supporting mathematical results: Lemma 2.1, character rigidity, Lemma 3.1, the 2-torsion reduction of Section 3 Case (1), both dihedral decompositions of Section 3.4, the commuting-conjugations reduction and Weierstrass $j$-invariant model of Section 4, and the isogeny evaluation, rational-real-part closure, and tensor–Hom multiplicity steps for Corollary 4.2, together with `2` checks: Lemma 3.1 on the non-split quaternion group $`Q_8`$ and synthetic model-consistency checks across the 10 abstract branches supplying no arithmetic instance).
- **12 of 28** checked statements (Proposition 2.2, Theorem 1.1 with (5), its twisted BSD–Deligne–Gross multiplicity assertion, its Section 3.3 rational-real-part specialization and nonnormal subextension clause, both nonnormal quartic formulas of Section 3.4, both branches of Corollary 4.1, the CM remark of Section 4, and both parts of Corollary 4.2, concerning the order of vanishing at $s = 1$) are proved from explicit hypotheses passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). These hypotheses are standard facts on arithmetic realization of the abstract interfaces (local completion match, signed analytic order and sign-twist induction laws, Mordell–Weil, fixed-field and normal-closure identifications, principal real root and Weierstrass twist descent, and rational isogeny and dual Tate-module product laws) and cited results of Chandler [Chandler] (Theorem A, Sections 5.3 and 10.6), OpenAI [OAI030] (Theorem 1.1 and Section 9), Goel [GoelPM] (Theorem A and Section 2.3), Goel [GoelGRH] (Theorem 3.1 and Sections 3.2–3.3), and Sutherland [Suth] (Corollary 21.2).

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `bsd_rank_totally_real_v2.pdf` — Preprint PDF (`v2`, 7 pages; MD5 `b4232b14de29061c12941525f2194fc3`)
- `bsd_rank_totally_real_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `fafb746d66ea19f8d4e3fccb7d7b89ef`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`28` compared statements: `16` unconditional [`14` supporting + `2` checks] + `12` from explicit hypotheses passed as theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`; `timestamps/v1/` carries the separate signed `v1` timestamp manifest)

## License

- Manuscript (`bsd_rank_totally_real_v2.pdf`, `bsd_rank_totally_real_v2.tex`, and earlier `v1` manuscript files): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 10:00:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v2/SHA256SUMS.txt) (34 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 13:45:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981069** (`2026-12-21 14:03:12 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
