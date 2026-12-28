# An improved bound for the fractional chromatic number of d-degenerate linear hypergraphs

**AI-assisted. Proved and checked by AI systems, not yet by a human expert.** The theorem has also been proved in the proof assistant Lean. I directed this work, and I am responsible for it. If you find a mistake, or an earlier paper that already has this result, please open an issue; corrections will be made in public.

Paper: [doi:10.5281/zenodo.25733145](https://doi.org/10.5281/zenodo.25733145), also here as [`paper/taking_turns.pdf`](paper/taking_turns.pdf). Part I is in plain words, without equations. Part II has the proof. Archive of this repository: [doi:10.5281/zenodo.25733297](https://doi.org/10.5281/zenodo.25733297).

## The result

A hypergraph is *linear* if two different edges share at most one vertex. It is *d-degenerate* if its vertices can be ordered so that each vertex is the last vertex of at most d edges. The *fractional chromatic number* is the smallest κ for which some random set without a complete edge contains every vertex with probability at least 1/κ.

**Theorem 1.** For r ≥ 2 and d → ∞, every linear, d-degenerate hypergraph with edges of size r + 1 has fractional chromatic number at most

(1 + o(1)) · ( r(2r − 1)/(r − 1) · d / log d )^(1/r).

There is no condition on short cycles.

- **Before:** Dhawan, Li, Methuku, Vo and Yuan ([arXiv:2610.08707](https://arxiv.org/abs/2610.08707), Corollary 5.1) have the same bound with 4r − 1 in place of 2r − 1. For edges of size 3 the constant inside the root goes from 14 to 6.
- **Still open:** they ask whether r is enough (2 for edges of size 3). Theorem 1 does not answer this.
- **Known for smaller classes:** without cycles of length four, the constant r was proved by Yu and Zhang ([arXiv:2610.06499](https://arxiv.org/abs/2610.06499), Corollary 1.6). The paper lists the other earlier work we know of; [`SOURCES.md`](SOURCES.md) says how far each source was read.

## What is proved, and what is only computed

- **Proved, by hand, in the paper:** Theorem 1. The proof does not use a computer.
- **Computed:** `checks/check_L.py` tests the main steps of the proof on small random hypergraphs, with exact fractions. This can show a mistake. It cannot prove a statement about large d, and the proof does not depend on it.
- **Proved in Lean 4 with Mathlib:** all of Theorem 1, without assumptions from other papers and with the three standard axioms only. See [`lean/README.md`](lean/README.md). Lean cannot tell whether a statement says what the paper says; that was compared by AI systems, not yet by a human.
- **Not claimed:** that the result was unknown. We did not find it in print, but our search was limited.

## Check it yourself

Python 3, standard library only, about ten seconds:

    python3 check_all.py

This runs the script for seeds 1, 2 and 3, compares the output with `expected/`, and prints the numbers that stand in the section "How it was checked" of the paper.

For the Lean proof see [`lean/README.md`](lean/README.md).

The PDF was made from `paper/taking_turns.tex` with [Tectonic](https://tectonic-typesetting.github.io).

## How it was made

The proof, the program and the text were produced with AI systems under my direction: Kimi (Moonshot AI), GLM (Z.ai) and DeepSeek (DeepSeek) in the app Open Math OS, Claude (Anthropic) and Gemini (Google). Agents that had not written this version of the proof went through it line by line. The Lean proof was written by AI systems too; Lean checks every step of it. The last section of the paper says who did what and what the checks caught. All of these readers are AI systems and can share blind spots. Anthropic, DeepSeek, Google, Moonshot AI and Z.ai have not reviewed or endorsed this work.

## Licence

Programs and Lean files: MIT (see `LICENSE`). Paper and texts: CC BY 4.0.

Sumit Pal, independent researcher
