# Full Epoch-31 source packet

This archive fills the raw-source/provenance bundle promised by this release README.

`EPOCH31-SOURCE-PACKET-2026-09-12.tar.gz`

SHA-256:

`c15ce1a45bc19a56aeaa67a3e59a8affd8a76d894597f18fe4fbc09b6c59a1f3`

Source session-export SHA-256:

`19e82a27bc0f82d23618698c0552a7bf0a3c5080d90d4cfb6dc7cff1919146ce`

The tarball contains the exact Epoch-31 materials extracted from the supplied session export:

- `ALL-EPOCH31-LEAN-SOURCES.lean.txt` — all **85** exported Lean theorem-attempt sources, including failed attempts for audit history;
- `ALL-EPOCH31-CABLE-RECEIPTS.jsonl` — all **85** corresponding cable receipt records;
- `RH-CHECKPOINT-EPOCH31.md` — canonical epoch handoff, including all eleven retractions;
- `RH-EPOCH31-LEDGER.md` — detailed round ledger;
- `SOURCE-VERIFY.json` and `SOURCE-EXPORT-INTEGRITY.md` — byte-level export verification and semantic-registry caveat;
- `SHA256SUMS` — member hashes;
- `branchQ_disc_detector.py` + recorded output;
- `branchP_interval_zeta.py` + recorded output;
- poison-arm output for the interval enclosure;
- `branchP_certified_integral.py` + recorded output;
- the blind-height output that killed `K984`.

## Browser-visible publication

The archive is not the only public surface. The checkpoint, 436-line ledger, integrity records, checksums, interval-zeta source/output, poison controls, certified-integral source/output, disc-detector source/output, and blind-height falsifier output are also committed directly in this directory as ordinary GitHub files.

`FORMAL-COVERAGE.md` gives a browser-visible claim-by-claim index of all 85 exported Lean attempts, including their `KERNEL_CHECKED` / `KERNEL_FAILED` status. The complete raw 85-source and 85-receipt concatenations remain preserved byte-for-byte inside the source packet, with hashes in `SHA256SUMS`.

The raw export reports zero hash mismatches, zero missing members, archive integrity pass and artifact-closure pass. Its top-level semantic-state flag is false because several emitted MSL forms were not recognized by the semantic reducer and one retraction target (`DC903`) could not be resolved by that projection. The reducer replay itself matches. For formal claims, theorem source plus cable receipt controls status.

This packet preserves the source state as exported. Post-export theorem probes and strengthened formal results committed later in this repository are separate, newer artifacts and do not rewrite the historical packet.
