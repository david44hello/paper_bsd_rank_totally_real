# Cryptographic Timestamp Proof — paper_bsd_rank_totally_real (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bsd_rank_totally_real (v1)`
- **Proof Package Generated:** `2026-12-21 10:00:38 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `31e887e905b8bd86293d09f20db4947160cb5f87f172b7bb50eb32b8e5eb923d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 10:00:32 UTC** (signed by DigiCert, serial `0x05582423A0CD65808B45FCF50627CF48`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 10:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bsd_rank_totally_real_v1.pdf` | 388,606 | `5d344fda250775e5fe968a1775b6e7fda4d00f109684197913465cedd589afb7` |
| `bsd_rank_totally_real_v1.tex` | 28,212 | `7eda2e9a7d580ebe54a132d582949846f82cde1a80f411c7f2a4d4516d9e03b8` |
| `bsd_rank_totally_real_v1_source.zip` | 10,743 | `bb13a08b63c253c9231a9e180999e9be8d0aa032fd09df9134f8e837186aae86` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `31e887e905b8bd86293d09f20db4947160cb5f87f172b7bb50eb32b8e5eb923d`) at **`2026-12-21 10:00:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bsd_rank_totally_real_v1.pdf.tsr` certifies `bsd_rank_totally_real_v1.pdf` (SHA-256 `5d344fda250775e5fe968a1775b6e7fda4d00f109684197913465cedd589afb7`) at **`2026-12-21 10:00:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `31e887e905b8bd86293d09f20db4947160cb5f87f172b7bb50eb32b8e5eb923d`) — **Pending Bitcoin confirmation — submitted 2026-12-21 10:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bsd_rank_totally_real_v1.pdf.ots` certifies `bsd_rank_totally_real_v1.pdf` (SHA-256 `5d344fda250775e5fe968a1775b6e7fda4d00f109684197913465cedd589afb7`) — **Pending Bitcoin confirmation — submitted 2026-12-21 10:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25482806
- **GitHub:** https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25482806`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bsd_rank_totally_real`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bsd_rank_totally_real (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bsd_rank_totally_real_v1.pdf` and `bsd_rank_totally_real_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
