# Another Results

[日本語](README.ja.md) · [All 128 records](ARCHIVE.md) · [Reference map](REFERENCES.md) · [Verification](REVIEW.md) · [Another](https://github.com/Soph1yzzz/Another)

A collection of proofs, counterexamples and supporting lemmas from two Erdős problems. Each record pairs the original argument with its Lean 4 statement, proof and internal review.

## Why 28?

How many distinct real numbers do you need to guarantee that you can pick five whose **32 subset sums are all different**, counting the empty sum?

**28 suffice.** The interesting part is how close you can get without succeeding. Take zero, the numbers 1 through 10, 12, 13 and 15, and their negatives.

![27 points on a number line. In the example choice 1 through 5, both 1 + 4 and 2 + 3 give 5.](witness.svg)

Every five you pick from these 27 points has a collision. You can [check all 80,730 choices](check27.py) with Python 3.11 in a few lines of code. That establishes the lower bound. The upper bound needs a separate argument about **every** set of 28 real numbers.

[27-point counterexample](results/888a4003ec17e60d/) · [Exact threshold theorem](results/b8ccd5928d8519f7/formal-statement.txt) · [Lean proof](results/b8ccd5928d8519f7/proof.lean)

## Other starting points

| Question | Where to start |
|---|---|
| What if we want six numbers instead of five? | [Six from 64 distinct reals](results/486a7b8e34061d98/) or 32 distinct positive reals. |
| Can a finite step be checked using rational arithmetic? | [Odd19](results/127320d95c3fce9f/) and its [2,127-node certificate](supplements/). |
| How many different distances can one vertex see? | [A strictly convex octagon](results/cc2a960ed9df356d/) has a vertex that sees at least four. |
| How sharp could a decagon bound be? | [A regular decagon](results/3cad1d0fbb83a9a9/) realizes five distances. This is a construction, one side of the question. |

## Browse by problem

| Problem | Research threads | Records |
|---|---|---:|
| Erdős #963 · Distinct subset sums | [Five from 32](ARCHIVE.md#five-from-32) · [Six from 64](ARCHIVE.md#six-from-64) · [Seven from 128](ARCHIVE.md#seven-from-128) | 111 |
| Erdős #982 · Distances from a vertex | [Octagons](ARCHIVE.md#octagons) · [Decagons](ARCHIVE.md#decagons) | 17 |

The headings describe research goals. The archive includes intermediate steps, alternative proofs and known results. Neither general problem is claimed solved here.

**20 December 2026 snapshot** · Published 21 December 2026 · [Machine-readable index](index.json) · [Rights](NOTICE.md)

Another checked the internal evidence signatures and alignment records at export. Independent replay and external review remain open. Publication of this collection is separate from approval of a solution to either problem. [What the checks cover](REVIEW.md)
