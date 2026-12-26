# Cryptographic Timestamp Proof — paper_bsd_rank_totally_real (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bsd_rank_totally_real (v5)`
- **Proof Package Generated:** `2026-12-26 23:35:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `037aac12402df427744540b1859d728212469eb7768db32b4d362bda387339f0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:35:23 UTC** (signed by DigiCert, serial `0xD30BE94791F631F44025285762AE39BD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bsd_rank_totally_real_v5.pdf` | 563,059 | `e9453635415f29cf00ec61cfac478f820007de4d5e065833e74cc7e3d62da918` |
| `bsd_rank_totally_real_v5.tex` | 47,613 | `fb2d5f77a9b5150520743658abe4085a34f7077d7617cac2d616cf8928d967c6` |
| `bsd_rank_totally_real_v5_source.zip` | 114,892 | `e6dba331888d25889bf835b0a2d6a423e142103288b997abc6191d10c277cdf8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `037aac12402df427744540b1859d728212469eb7768db32b4d362bda387339f0`) at **`2026-12-26 23:35:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bsd_rank_totally_real_v5.pdf.tsr` certifies `bsd_rank_totally_real_v5.pdf` (SHA-256 `e9453635415f29cf00ec61cfac478f820007de4d5e065833e74cc7e3d62da918`) at **`2026-12-26 23:35:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `037aac12402df427744540b1859d728212469eb7768db32b4d362bda387339f0`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bsd_rank_totally_real_v5.pdf.ots` certifies `bsd_rank_totally_real_v5.pdf` (SHA-256 `e9453635415f29cf00ec61cfac478f820007de4d5e065833e74cc7e3d62da918`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670442
- **GitHub:** https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670442`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bsd_rank_totally_real`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bsd_rank_totally_real_v5.pdf` and `bsd_rank_totally_real_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
