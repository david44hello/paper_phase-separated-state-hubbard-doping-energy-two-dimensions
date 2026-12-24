# Cryptographic Timestamp Proof — paper_phase-separated-state-hubbard-doping-energy-two-dimensions (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_phase-separated-state-hubbard-doping-energy-two-dimensions (v1)`
- **Proof Package Generated:** `2026-12-24 01:00:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `051798807be28903e5efe00ff8c442491458ce175158191bfa8398c210746230`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 01:00:21 UTC** (signed by DigiCert, serial `0xB80A816C73554A927DF9622A273970BF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 01:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf` | 650,013 | `750c9ba2171450127b6f064e84ba7303f1b2d694fecfafbe054016b61809af10` |
| `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.tex` | 134,011 | `07e5fc36996912d21000d0898f1506abdf13bfe6d9366607b18c7c2e1bf2d19a` |
| `phase_separated_state_hubbard_doping_energy_two_dimensions_v1_source.zip` | 43,530 | `9e7fad8c4a002d5a30161c667da7c7ce4b8ad30a4ccad1aa6686063b85d8e5c6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `051798807be28903e5efe00ff8c442491458ce175158191bfa8398c210746230`) at **`2026-12-24 01:00:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf.tsr` certifies `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf` (SHA-256 `750c9ba2171450127b6f064e84ba7303f1b2d694fecfafbe054016b61809af10`) at **`2026-12-24 01:00:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `051798807be28903e5efe00ff8c442491458ce175158191bfa8398c210746230`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf.ots` certifies `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf` (SHA-256 `750c9ba2171450127b6f064e84ba7303f1b2d694fecfafbe054016b61809af10`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25584891
- **GitHub:** https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25584891`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_phase-separated-state-hubbard-doping-energy-two-dimensions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf` and `phase_separated_state_hubbard_doping_energy_two_dimensions_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
