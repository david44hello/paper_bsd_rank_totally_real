# The Birch and Swinnerton-Dyer Rank Conjecture Proven Over Every Totally Real Field

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/KQURO.JYFKV  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25670442  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25482805  
**Hexagon Math:** https://hexagonmath.org/2612.05509

## Abstract

We prove the Birch and Swinnerton-Dyer rank equality for every elliptic curve over every totally real number field, with no modularity assumption. For a curve defined over such a field, the equality persists over every subextension (containing the base field) of a finite abelian extension of a finite totally real extension, including nonnormal fields of mixed signature. For a Galois extension of this kind, we prove the Birch–Swinnerton-Dyer–Deligne–Gross multiplicity formula for each Artin character with rational real part. Building on modularity over imaginary quadratic fields, we also treat finite multiquadratic base changes of curves over imaginary quadratic fields, and curves over CM fields with totally real j-invariant different from 0 and 1728. Combining our earlier uniform potential modularity and twisted L-function continuation theorems (holomorphic at s=1) with Chandler's rank theorem for modular elliptic curves, we use cyclic induction on totally real bases and sign-orbit decompositions for nonreal extensions. The result concerns the order of vanishing alone.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/lean

## Contents

- `paper/bsd_rank_totally_real_v5.pdf`: the paper (v5, 12 pages).
- `paper/bsd_rank_totally_real_v5.tex`: its LaTeX source.
- `paper/fig1_bsd_landscape.pdf, paper/fig2_d8_lattice.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 10:00:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v2/SHA256SUMS.txt) (34 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 13:45:56 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981069** (`2026-12-21 14:03:12 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 17:00:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 21:12:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981474** (`2026-12-24 21:43:05 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 23:35:23 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 23:35 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
