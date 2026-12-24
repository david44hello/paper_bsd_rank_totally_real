# Cryptographic Timestamp Proof — paper_bsd_rank_totally_real (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bsd_rank_totally_real (v3)`
- **Proof Package Generated:** `2026-12-24 17:00:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a8e60828b7643eb8f4ebd8dad3d5220fb75fdda955337623c2e00801418e1d30`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 17:00:21 UTC** (signed by DigiCert, serial `0x57CEE1266D53D6D74E2B9ACCC1F649FE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 17:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bsd_rank_totally_real_v3.pdf` | 389,770 | `576c219c3f5d21f8b309ee599ca0b1044488dc2bd122472e4b0326e7ddba0b2b` |
| `bsd_rank_totally_real_v3.tex` | 28,793 | `6229daf256924c4da486bb2ade40c1c917ceda8a12bf7a2c8c3d04ecd33829e9` |
| `bsd_rank_totally_real_v3_source.zip` | 10,845 | `a1fb1b488d71986ab9620b2a7fade92974a35e64204f593719d26331e827afd5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a8e60828b7643eb8f4ebd8dad3d5220fb75fdda955337623c2e00801418e1d30`) at **`2026-12-24 17:00:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bsd_rank_totally_real_v3.pdf.tsr` certifies `bsd_rank_totally_real_v3.pdf` (SHA-256 `576c219c3f5d21f8b309ee599ca0b1044488dc2bd122472e4b0326e7ddba0b2b`) at **`2026-12-24 17:00:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a8e60828b7643eb8f4ebd8dad3d5220fb75fdda955337623c2e00801418e1d30`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bsd_rank_totally_real_v3.pdf.ots` certifies `bsd_rank_totally_real_v3.pdf` (SHA-256 `576c219c3f5d21f8b309ee599ca0b1044488dc2bd122472e4b0326e7ddba0b2b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25607697
- **GitHub:** https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25607697`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bsd_rank_totally_real`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bsd_rank_totally_real (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bsd_rank_totally_real_v3.pdf` and `bsd_rank_totally_real_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
