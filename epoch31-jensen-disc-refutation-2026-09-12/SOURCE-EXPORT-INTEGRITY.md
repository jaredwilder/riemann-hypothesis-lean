# Source export integrity — Epoch 31 publication

Source ZIP SHA-256: `19e82a27bc0f82d23618698c0552a7bf0a3c5080d90d4cfb6dc7cff1919146ce`

The supplied export reports:

- manifest verification: **pass**
- hash mismatches: **0**
- missing members: **0**
- archive integrity: **pass**
- artifact closure: **pass** (`291` included referenced artifacts, `0` missing blobs)
- semantic reducer replay: **matches**

The export's overall `ok` flag is false because the semantic-state conformance layer does not parse several emitted forms and cannot resolve one retraction target (`DC903`). The raw theorem files, receipts, checkpoint and ledger are present. This is a registry/projection defect, not evidence that a Lean theorem failed kernel checking.

Publication authority order:

1. theorem source + cable receipt;
2. raw checkpoint/ledger/transcript;
3. derived semantic projection where parsed successfully.
