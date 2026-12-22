# Proof outline

The exact declaration `erdos963_real128_ordinary_ds7` is in [proof.lean](proof.lean). For the chosen seven-point set, the subsets may have any cardinalities, and the empty subset is included.

1. Supply the positive odd bounds for five, eight, seventeen and thirty-five inputs. The signed AFF14 and ordinary Odd8 results discharge the hypotheses of the Odd17 lemma. Odd35 applies to an exact 35-element subset; the seven-point witness is transported back through an injective map.
2. Apply the parity recurrence to obtain the positive threshold ladder 7 → 14 → 30 → 64.
3. Use nonzero absolute magnitudes of the real inputs and restore a sign for each selected entry. The pinned transport theorem handles the real-to-integer model, preservation of the relevant relations, and arbitrary real inputs including zero or opposite signs.

[All seven exact inputs](replay/provenance.json) are included. This is the lower-bound direction at 128, not an exact-threshold result.
