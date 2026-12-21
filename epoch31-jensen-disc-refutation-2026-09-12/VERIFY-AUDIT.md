# Epoch 31 export integrity audit

The supplied export reports:

- `archive_integrity_ok`: **true**
- `artifact_closure_ok`: **true**
- zero hash mismatches
- zero missing members
- `semantic_state_ok`: **false**
- top-level `ok`: **false** only because the semantic-state conformance check failed

## Why semantic state failed

The reducer did not recognize forms emitted during Epoch 31:

- `ASYMMETRY_LEDGER` ×1
- `FALSIFIER` ×1
- `DECISION_CRITERION` ×1
- `RETRACT` ×3
- `WHY_IT_DOES_NOT_MOVE_THE_TARGET` ×1
- `VACUITY_AUDIT` ×1

Because `DECISION_CRITERION` was unparsed, the reducer also reported `RETRACTION_TARGET_UNKNOWN` for `DC903`.

This is an exporter / registry-parity defect, **not data loss**. The raw transcript contains those blocks verbatim and the cable theorem/receipt directories are present.

## Authority rule for this release

For Epoch 31:

1. raw Lean source + raw cable receipt control formal status;
2. raw transcript, checkpoint and ledger control retraction/supersession history;
3. the derived semantic projection is used only for forms the reducer actually parsed.

The broken semantic projection must not silently resurrect the three unparsed retractions.

## Export closure

The export reports artifact closure of **4371 referenced / 291 included / 0 missing**, with no omitted/capped lines reported by the exporter.

The canonical RH repository therefore treats the uploaded export as byte-complete while explicitly quarantining its derived semantic-state projection.
