# Beal's equation A¹⁷ + B¹⁷ = C⁵ in Lean

A Lean 4 / Mathlib proof of the following theorem.

> If A, B, C are positive integers with A¹⁷ + B¹⁷ = C⁵, then A, B and C have a common divisor
> greater than 1.

It also proves a stronger signed theorem, which rules out every nonzero primitive integer solution:
a¹⁷ + b¹⁷ = c⁵ has no solution in integers with abc ≠ 0 and gcd(a, b, c) = 1, whatever the signs.

The first form is the Beal conjecture as stated in Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/BealConjecture.lean)
(`BealConjecture.bealConjecture`), with the exponents fixed to x = 17, y = 17, z = 5.

The proof is unconditional. It assumes no results from the literature and no unproved hypotheses:
the class-group fact it needs about ℚ(ζ₈₅) is proved inside Lean. See [NOTE.md](NOTE.md) for the
mathematics, prior work and what is and is not claimed.

## Files

- `Challenge.lean`: the statements to audit. They import two Mathlib files and use only natural-number
  and integer arithmetic, `Finset.gcd` and `Int.gcd`.
- `Solution.lean`: the same statements, proved from the development.
- `Proofs/Beal/`: the proof development, 140 modules. The main file is
  [`Proofs/Beal/Seventeen.lean`](Proofs/Beal/Seventeen.lean). Some comments name scripts or notes by
  their path in the original working repository; those files are not part of this release.
- `comparator.json`: the configuration for `lake comparator`.
- `formalization.yaml`: metadata for the [Palomar registry](https://palomar-registry.org/).
- `repro/`: a clean-checkout reproduction script and a Linux Dockerfile. See
  [repro/README.md](repro/README.md).
- `MANIFEST.sha256`: SHA-256 of each proof file and of the toolchain pins.

## Check it

```sh
lake exe cache get
lake build                      # a few minutes on a recent laptop once Mathlib is cached
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator   # Linux with bubblewrap; nanoda ships in the toolchain bin
repro/reproduce.sh              # build, source scan, leanchecker replay, statement and axiom check
```

`#print axioms` on both theorems gives only `propext`, `Classical.choice` and `Quot.sound`.

## Authorship and AI use

The proofs were written by AI coding agents (Claude Code and Codex) under the direction of
Thor Matthiasson, who is responsible for this work. There has been no human mathematical review yet.
See `formalization.yaml` for details.

## License

Apache-2.0. See [LICENSE](LICENSE).
