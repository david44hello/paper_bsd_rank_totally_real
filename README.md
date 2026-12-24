# The Birch and Swinnerton-Dyer Rank Conjecture Proven Over Every Totally Real Field

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**MathPreprints:** [mathpreprints.org/KQURO.JYFKV](https://mathpreprints.org/KQURO.JYFKV)  
**Version:** `v3` (First version: December 21, 2026, 10:01 UTC; This version: 2026-12-24, 17:00 UTC; mathematics unchanged since `v1`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25607697](https://doi.org/10.5281/zenodo.25607697) · [Zenodo (`v2`): 10.5281/zenodo.25490669](https://doi.org/10.5281/zenodo.25490669) · [Zenodo (`v1`): 10.5281/zenodo.25482806](https://doi.org/10.5281/zenodo.25482806) · [Latest version (Zenodo): 10.5281/zenodo.25482805](https://doi.org/10.5281/zenodo.25482805) · [Hexagon: 2612.05509](https://hexagonmath.org/2612.05509)  
**GitHub release tags:** [`v3`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v3) · [`v2`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v2) · [`v1`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v1) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps)

[Read the `v3` paper](bsd_rank_totally_real_v3.pdf) · [`v3` LaTeX source](bsd_rank_totally_real_v3.tex)

## Abstract

We prove the Birch and Swinnerton-Dyer rank equality for every elliptic curve over every totally real number field. For a curve defined over such a field the equality persists over every intermediate field of a finite abelian extension of a totally real overfield, including nonnormal fields of mixed signature. For a Galois extension of this kind we prove the Birch–Swinnerton-Dyer–Deligne–Gross multiplicity formula for each Artin character with rational real part. We also treat curves over imaginary quadratic fields and their multiquadratic base changes, and curves over CM fields with totally real j-invariant different from 0 and 1728. The proof descends Chandler's rank theorem for modular elliptic curves using potential modularity and cyclic induction. A decomposition of permutation representations into inductions of quadratic characters handles the nonreal fields. The result concerns the order of vanishing alone.

## Lean 4 Formalization (Partial; Full Formalization Forthcoming)

The existing partial Lean 4.35.0 formalization preserved in [`lean/`](lean/) (unchanged from tag `v2`; checked with `lake comparator` using `nanoda 0.4.32`) contains 28 compared statements: 16 proved unconditionally (14 supporting mathematical results and 2 checks) and 12 proved from explicit hypotheses passed as theorem inputs (not custom Lean axioms). An audit of the `v2` formalization found that 25 of its 62 explicit hypotheses are steps of this paper itself alongside external citations and standard arithmetic-interface facts; full Lean formalization is forthcoming. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact breakdown.

## Contents

- `bsd_rank_totally_real_v3.pdf` — Preprint PDF (`v3`, 7 pages; MD5 `4828a33fcdbe840d759024158bf06ac9`)
- `bsd_rank_totally_real_v3.tex` — Complete standalone LaTeX source (`v3`; MD5 `b3d6417b9cef0920cd1642670b04a896`)
- `lean/` — Partial Lean 4.35.0 formalization preserved from `v2` ([`lean/README.md`](lean/README.md))
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files (excluding `timestamps/`)

## License

- Manuscript (`bsd_rank_totally_real_v3.pdf`, `bsd_rank_totally_real_v3.tex`, and earlier tagged manuscript versions): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 10:00:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v2/SHA256SUMS.txt) (34 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 13:45:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981069** (`2026-12-21 14:03:12 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:00:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
