# Cryptographic Timestamp Proof — paper_phase-separated-state-hubbard-doping-energy-two-dimensions (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_phase-separated-state-hubbard-doping-energy-two-dimensions (v2)`
- **Proof Package Generated:** `2026-12-24 23:00:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `93d0f074ea3f8e4878c71b54598a0861984f64bcfbd13a3923f1c8913ba4c5d4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 23:00:22 UTC** (signed by DigiCert, serial `0x08100E9AC4AD4A28D28805EB0C03D50F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 23:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf` | 1,235,550 | `7d71d02a42831d13d7649781f7c617ea33a1a8fa2ca77f9b81efac30dc8ad63c` |
| `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.tex` | 179,366 | `8592d7a99ad90b8516b75da5f801e2ed0a406823ca85e79e3df99ed61bf8c591` |
| `phase_separated_state_hubbard_doping_energy_two_dimensions_v2_source.zip` | 1,900,640 | `8bf4c6499b8f6fe1add720e748e051ca5fa9880c0f6a16fee0a09bbc2b4c4726` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `93d0f074ea3f8e4878c71b54598a0861984f64bcfbd13a3923f1c8913ba4c5d4`) at **`2026-12-24 23:00:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf.tsr` certifies `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf` (SHA-256 `7d71d02a42831d13d7649781f7c617ea33a1a8fa2ca77f9b81efac30dc8ad63c`) at **`2026-12-24 23:00:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `93d0f074ea3f8e4878c71b54598a0861984f64bcfbd13a3923f1c8913ba4c5d4`) — **Pending Bitcoin confirmation — submitted 2026-12-24 23:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf.ots` certifies `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf` (SHA-256 `7d71d02a42831d13d7649781f7c617ea33a1a8fa2ca77f9b81efac30dc8ad63c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 23:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610769
- **GitHub:** https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610769`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_phase-separated-state-hubbard-doping-energy-two-dimensions`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_phase-separated-state-hubbard-doping-energy-two-dimensions (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf` and `phase_separated_state_hubbard_doping_energy_two_dimensions_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
