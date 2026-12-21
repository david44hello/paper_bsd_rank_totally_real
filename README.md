# The Birch and Swinnerton-Dyer Rank Conjecture Proven Over Every Totally Real Field

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v1 (December 21, 2026, 10:01 UTC)  
**Zenodo DOI:** https://doi.org/10.5281/zenodo.25482806 (latest version: https://doi.org/10.5281/zenodo.25482805)  
**MSC 2020:** 11G40 (Primary); 11G05, 11F80, 11R42 (Secondary)

## Summary

We prove the Birch and Swinnerton-Dyer rank equality for every elliptic curve over every totally real number field. For a curve defined over such a field, the rank equality persists over every intermediate field of a finite abelian extension of a finite totally real overfield, including nonnormal fields of mixed signature. For a Galois extension of this kind, we prove the Birch–Swinnerton-Dyer–Deligne–Gross multiplicity formula for each Artin character with rational real part. We also treat elliptic curves over imaginary quadratic fields and their multiquadratic base changes, elliptic curves over CM fields with totally real $j$-invariant different from $0$ and $1728$, and isogeny-split abelian varieties over these extensions.

## Contents

- `bsd_rank_totally_real_v1.pdf` — Preprint PDF (7 pages).
- `bsd_rank_totally_real_v1.tex` — Self-contained LaTeX source (`amsart`, builds cleanly with `pdflatex`).
- [`timestamps/`](https://github.com/david44hello/paper_bsd_rank_totally_real/tree/main/timestamps) — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps).

## Build Instructions

```bash
pdflatex -interaction=nonstopmode bsd_rank_totally_real_v1.tex
pdflatex -interaction=nonstopmode bsd_rank_totally_real_v1.tex
```

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 10:00:32 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
