# Erdős Problem 504 in Lean 4

For a set of $N$ points in the plane, consider the largest angle formed by three distinct points. The minimax angle $\alpha_N$ is the largest lower bound on that angle guaranteed for every such set. The Lean definition represents points by complex numbers and takes the supremum over guaranteed bounds in $[0,\pi]$.

This package proves the two Erdős–Szekeres endpoint equalities, Sendov’s upper bound on every branch, and the exact values for five through eight points. It also gives two counterexamples to an intermediate counting estimate in Sendov’s proof. The full Sendov equality for $n \ge 4$ remains unproved here.

## The six checked declarations

All names below belong to the namespace `Erdos504`.

| Declaration | Result |
| --- | --- |
| `erdos_504` | $\alpha_{2^n} = (1-1/n)\pi$ for $n \ge 3$. |
| `erdos_504.variants.endpoint` | $\alpha_{2^n-1} = (1-1/n)\pi$ for $n \ge 3$. |
| `sendov_upper` | For $n \ge 3$ and $2^{n-1}<N\le 2^n$, the upper bound is $(1-2/(2n-1))\pi$ through $N=2^{n-1}+2^{n-3}$, inclusive, and $(1-1/n)\pi$ above that cutoff. |
| `sendov_three` | $\alpha_5=3\pi/5$ and $\alpha_6=\alpha_7=\alpha_8=2\pi/3$. |
| `sendov_s2_five` | A five-point configuration in general position attains maximum angle $7\pi/11$, corresponding to $u=11/2$ in Sendov’s notation. |
| `sendov_s2_ten` | A ten-point configuration in general position attains maximum angle $11\pi/15$, corresponding to $u=15/2$. |

## The counting estimate

Sendov represents an ordinary configuration of $s$ points in general position by $s$ primitive circles, one per point. This satisfies his definition of a perfect generalized configuration. On printed page 40, case s.2 of the induction for Lemma 4.1 gives a maximum of $2^n+2^{n-s+1}$ at fixed $s$, with $n=\lfloor u/2\rfloor$ and $2n+1\le u<2n+2$. The five-point certificate gives $n=2$, for which the estimate is $4+1/4$. The ten-point certificate gives $n=3$, for which it is $8+1/64$. Both cardinalities satisfy the weaker bound $2^n+2^{n-2}$ asserted in Lemma 4.1. The two certificates are compatible with Sendov’s final formula. [Sendov’s article](https://doi.org/10.1007/BF01874605) · [Scanned volume, printed page 40](https://real-j.mtak.hu/7467/1/ActaMathHung_69.pdf#page=42)

The Lean proofs establish the existence of the two configurations. Starting from a configuration with smaller maximum angle, a continuous deformation flattens the points onto a line while keeping them distinct. The maximum over the finitely many triples then attains the prescribed intermediate value. A maximum strictly below $\pi$ excludes every collinear triple. [Counterexample proofs](Erdos504Sendov/Counterexamples.lean)

For the full interval formula, two lower bounds remain at $N=2^{n-1}+1$ and $N=2^{n-1}+2^{n-3}+1$. The theorem `sendov_of_lower_bounds` gives the precise reduction. [Remaining lower bounds](Erdos504Sendov/SendovBounds.lean)

## Verification and provenance

Run the project with Lean and Mathlib `v4.35.0-rc2`. The following commands build the library, replay the solution, and check the sources and metadata.

```sh
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

On Linux with Bubblewrap installed, `bash scripts/verify-comparator.sh` compares the six declarations with the challenge and runs Lean, NanoDa and con-ron. The local verification transcript records the commands, exit codes, permitted axioms, and the unsandboxed comparator run. [Comparator configuration](comparator.json) · Local transcript at `.lake/verification.txt`

The definition of `minimaxAngle` and the two endpoint theorem signatures reproduce the Apache-2.0 Formal Conjectures source. All proof code in this repository was written for this project using Lean and Mathlib. The six deliberate `sorry` placeholders in `Challenge.lean` specify the comparison statements. The proofs are exported through `Solution.lean`. [Pinned upstream file](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/504.lean) · [Provenance metadata](formalization.yaml) · [License](LICENSE)

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
