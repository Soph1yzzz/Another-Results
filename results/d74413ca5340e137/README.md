# Seven from 128

Every set of **at least 128 distinct real numbers** contains seven whose **128 subset sums are pairwise distinct**, including the empty sum. This gives **f(128) ≥ 7** for Erdős #963. It does not assert that 128 is the smallest sufficient size or that the conjecture holds for every size.

相異なる実数128個以上から、空集合を含む128通りの部分集合の和がすべて異なる7個を選べます。Erdős #963 の有限ケースです。128個が最小であることや一般形は主張しません。

[Exact Lean statement](formal-statement.txt) · [Lean source](proof.lean) · [Proof outline](proof.md) · [Another certification](certification.json) · [Source provenance](replay/provenance.json)

## Reproduce / 再現

Use Linux x86-64 or WSL2 with Bash, Git, GNU sha256sum and elan. Lean is pinned to **4.36.0** (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). Allow 15 GiB of free disk and preferably 10 GiB of available RAM. The initial toolchain and Mathlib download requires network access.

From the repository root, with a fresh Mathlib directory outside this repository:

```sh
elan toolchain install leanprover/lean4:v4.36.0
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git ../mathlib-f128
(cd ../mathlib-f128 && lake exe cache get Mathlib)
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 bash results/d74413ca5340e137/replay/verify.sh ../mathlib-f128
```

The verifier checks Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, uses the revision's locked dependencies, checks the SHA-256 digests of the eight exact sources, runs the axiom parser regressions, and recompiles seven dependency modules and the target in a fresh temporary directory. It checks that Lean reports exactly `propext`, `Classical.choice` and `Quot.sound`, regardless of order. Extra axioms (including `sorryAx`), missing, malformed, or duplicate reports are rejected. No Another server or database is required.

正式認定された本体と署名付き検証を通った依存7本のLean原典は変更していません。上記コマンドは固定環境で再コンパイルし、使用公理の集合が標準3公理と完全一致することを検査します。

## Prior work / 先行研究

[Patil's pinned record](https://github.com/TanmayPatil-1/math-research-records/blob/108e85247360ff1c5839c077acb4ffa254888af2/records/erdos-963-finite/Ranges511.md) already reports the numerical result on a range containing 128. [NoelSilva's AE draft](https://github.com/sivouyair/erdos-963-dissociation/blob/2bef538b28e3f1337212e6b22893e537cdefd89c/README.md) gives related computer-assisted work. [Ozols's Lean results](https://github.com/cozuya/erdos-963-dissociated/blob/008501885acae25b3cad14a35a13ad80fba2820b/Verification.lean) and the [six-from-64 receipt](https://isitsolved.com/lean/receipts/8a11f868a46c) have different scopes. This is the exact end-to-end Lean proof and Another certification of this bounded result, not a claim of priority. Public reproduction checks the source and theorem, not Another's internal signatures.
