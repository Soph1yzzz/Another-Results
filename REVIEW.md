# Reading a proof package

[Overview](README.md) · [Full archive](ARCHIVE.md) · [Reference map](REFERENCES.md)

## Follow one argument

Start with the [threshold of 28](results/b8ccd5928d8519f7/). Compare the original claim in [theorem.json](results/b8ccd5928d8519f7/theorem.json) with the [formal statement](results/b8ccd5928d8519f7/formal-statement.txt). The statement has three parts. Fourteen positive reals suffice, 28 arbitrary reals suffice, and a particular set of 27 fails.

| File | What to check |
|---|---|
| `theorem.json` and `proof.md` | Original statement, assumptions and submission. Some submissions contain code or wording from before verification. |
| `formal-statement.txt` and `proof.lean` | Quantifiers, hypotheses and the formal derivation. Check imports before replay. |
| `certification.json` | Toolchain, evidence binding and internal review. The export records the signature check without a standalone signature verifier. |
| `novelty.json` | Literature comparisons, limits and review status. |
| `dependencies.json` and `manifest.json` | Pinned revisions, file digests and omitted material. |

## Three different checks

Run these commands from the repository root with Python 3.11.

```sh
python verify.py
python check27.py
```

1. **File integrity.** The first command checks 128 records against the local manifests and index. It also checks the [Odd19 supplement](supplements/) against the original digest. This assumes trusted manifests.
2. **A mathematical computation.** The second command tests every five-element choice from one set of 27 integers. It reproduces the lower bound only. Each choice has 32 possible subset sums. The script stops checking that choice as soon as two different subsets have equal sums.
3. **Formal replay.** Neither command runs Lean. The original records used Lean 4.36.0 under Policy 4. See the [verifier setup](https://github.com/Soph1yzzz/Another/blob/main/docs/verification.md). Review all code and isolate it before execution. The verifier environment is a separate prerequisite.

## Limits of this snapshot

- 53 packages carry dependency pins. 22 Lean files import generated `HubDep_` modules. The reference map helps locate related records but cannot recreate the module environment.
- Eight original packages omit attachments. The [Odd19 certificate](supplements/) is now supplied separately. Execution logs and other excluded material remain outside the export.
- The octagon submission describes an earlier stage in its assumptions. Compare that [original wording](results/cc2a960ed9df356d/theorem.json) with the [formal target](results/cc2a960ed9df356d/formal-statement.txt) and [later record](results/cc2a960ed9df356d/certification.json).
- Internal novelty labels count 43 known results, 79 uncertain cases, four partial advances, one new proof and one potentially novel result. The separate review field lists 124 reviewed and four unassessed. These labels establish no priority claim.
- All 128 manifests leave independent reproduction and license review open. See [rights](NOTICE.md).
