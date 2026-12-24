# Cryptographic Timestamp Proof — paper_bsd_rank_totally_real (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bsd_rank_totally_real (v4)`
- **Proof Package Generated:** `2026-12-24 21:12:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `caa65a817be86b54036ed6f568f1ea07ac912260de2e6ccd36412742a68a5c4f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 21:12:12 UTC** (signed by DigiCert, serial `0xBD974EB7AA74BFEC00DBD3DA8A08F01D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 21:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bsd_rank_totally_real_v4.pdf` | 562,818 | `4b46477d92a0f0ea07ac26327b358bd20d6d4dd042f3bc5a4c438d42d1e93cfb` |
| `bsd_rank_totally_real_v4.tex` | 47,293 | `ec304ebab186af487b617c259f1a32de87230b78ea8edf5db3c5a4de72024df2` |
| `bsd_rank_totally_real_v4_source.zip` | 114,839 | `1c39fb0b136478fb100a19ca953adc07bad20746c6b870bcb057dcc89949be59` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `caa65a817be86b54036ed6f568f1ea07ac912260de2e6ccd36412742a68a5c4f`) at **`2026-12-24 21:12:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bsd_rank_totally_real_v4.pdf.tsr` certifies `bsd_rank_totally_real_v4.pdf` (SHA-256 `4b46477d92a0f0ea07ac26327b358bd20d6d4dd042f3bc5a4c438d42d1e93cfb`) at **`2026-12-24 21:12:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `caa65a817be86b54036ed6f568f1ea07ac912260de2e6ccd36412742a68a5c4f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bsd_rank_totally_real_v4.pdf.ots` certifies `bsd_rank_totally_real_v4.pdf` (SHA-256 `4b46477d92a0f0ea07ac26327b358bd20d6d4dd042f3bc5a4c438d42d1e93cfb`) — **Pending Bitcoin confirmation — submitted 2026-12-24 21:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25614194
- **GitHub:** https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v4
- **Wayback Machine** (`https://zenodo.org/records/25614194`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_bsd_rank_totally_real/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_bsd_rank_totally_real`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bsd_rank_totally_real (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bsd_rank_totally_real_v4.pdf` and `bsd_rank_totally_real_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
