# Lean proof of Theorem 1

Theorem 1 of the paper is proved in the proof assistant Lean 4 with the library Mathlib. The proof is complete: no `sorry`, no `native_decide`, and no axioms except the three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What to read

You do not have to read the 57 proof files. Lean checks them. What Lean cannot tell is whether the statement says what the paper says.

**The easiest file to read is [`files/Restatement.lean`](files/Restatement.lean).** Its theorem `bridge_theorem1` is the whole of Theorem 1 on one page, in the terms of Mathlib only and without the definitions of this proof. It is derived from `theorem_L`. An AI session (Claude) wrote it that had written neither the paper nor the proof.

The proof itself uses these three pieces:

- `InLinear` in [`files/Assembly.lean`](files/Assembly.lean): a finite set `E` of edges on the vertices 0, ..., n−1. Every edge has r + 1 vertices, two different edges share at most one vertex, and in some order of the vertices each vertex is the last vertex of at most d edges.
- `FracChromLE E κ` in the same file: there is a random set of vertices that never contains a complete edge and contains each vertex with probability at least 1/κ. This is "the fractional chromatic number is at most κ" as the paper defines it.
- `theorem_L` at the end of [`files/Skeleton.lean`](files/Skeleton.lean): for every r ≥ 2 and every real C > r(2r−1)/(r−1) there is a d₀ such that for all d ≥ d₀, all n and all `E` with `InLinear E r d`, `FracChromLE E ((C · d / log d)^(1/r))` holds.

This is the whole of Theorem 1. Nothing is assumed from other papers.

[`files/Sanity.lean`](files/Sanity.lean) tests the two definitions: an example that satisfies `InLinear`, one that does not, and a proof that `FracChromLE E κ` with an edge in `E` forces κ > 1, so the conclusion is not empty.

## What is not in Lean

The earlier results that the paper quotes, the comparison of the constants, the lower bound, and Section 6 ("Where the method stops").

## Where the Lean proof differs from the printed one

It follows the same steps. In Lemma 4 it uses the constant 4 where the paper has 2, which is weaker and enough. Lemmas 5 and 6 and the end of the proof are stated with explicit constants instead of 1 + o(1).

| Paper | Lean |
|---|---|
| Lemma 2 | `S2_identity`, `S7_markov` |
| Lemma 3 | `lemma_T`, `S6_F_bounds` |
| Lemma 4 | `S3_recursion` |
| Lemma 5 and the choice of the parameters | `S5_analysis` |
| Lemma 6 | `S4_moment` |
| Theorem 1 | `penultimate`, `theorem_L` |

## How to check it

You need Lean 4.35.0-rc3 and a compiled Mathlib at commit `c55e6e786f49471c72fbddbec5415808896aec1e` (24 September 2026). The usual way to get them, which we have not tried again:

    git clone https://github.com/leanprover-community/mathlib4
    cd mathlib4 && git checkout c55e6e786f49471c72fbddbec5415808896aec1e && lake exe cache get

Then, in this folder:

    python3 build.py PATH/TO/mathlib4 NEW_FOLDER

It compiles all files from source, four at a time, and prints the axioms at the end. It took about nine minutes on a busy Mac mini. Our output is in `expected_output.txt`; `shasum -a 256 -c SHA256SUMS` compares the files. The files were written with Lean 4.37.0 and compiled there, according to the log of the AI agents that wrote them. For Lean 4.35.0-rc3 one library lemma with a newer name had to be replaced by a short proof, in `S5Limits.lean` and `S5FinalH2.lean`. No statement changed.

## Who made it and who checked it

The definitions, the theorem and the plan of the proof were written by Claude, the proofs mostly by AI agents built on Kimi, GLM and DeepSeek in the app Open Math OS. The statement was fixed before the proofs were written, and it did not change. One agent that wrote no proof compared the statements with the paper, another rebuilt all files from a clean copy, and Claude rebuilt them on another computer with another version of Lean. A separate Claude session that had written neither the statement nor the proof rebuilt them once more, and wrote `Restatement.lean`. No human expert has compared the statement with the paper yet. Some comments in the files name folders that are not public; they do not affect the proofs.
