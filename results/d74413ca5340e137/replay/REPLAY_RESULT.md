# Release replay

The published replay script completed with exit code 0 on Linux x86-64 on 22 December 2026, using Lean 4.36.0 (commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All eight original Lean files were compiled to newly built modules in a fresh output directory. SHA-256 checks passed before and after compilation. Lean emitted linter and deprecation warnings from the unmodified sources, but no errors.

The parser accepted all six orders of the permitted axioms and rejected 25 regression fixtures covering malformed, missing, duplicated, extra, or unknown output. The final theorem's actual Lean output was:

```text
'erdos963_real128_ordinary_ds7' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This was a release replay of the exact sources, not external peer review or a public verification of Another's internal signatures.
