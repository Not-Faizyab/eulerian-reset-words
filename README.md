# Exact reset thresholds for two-letter Eulerian automata

A *reset word* of an automaton is a word that takes every state to the same state. The length of a shortest one is the
*reset threshold*.

**Result.** For every odd n ≥ 5 the two-letter Eulerian automaton with n states in a series first found by Martyugin (unpublished)
has reset threshold exactly (n² − 5)/2, as was conjectured. With states 0, …, n−1 its letters are

- c: 0 → 0, 1 → 0, y → n+1−y
- d: n−1 → 1, y → n−1−y

For n = 2m+1 the word (d²(cd)^m)^(m−1) d²(cd)^(m−1) is a shortest reset word. For n = 5 this is `ddcdcdddcd`.

The automaton belongs to a two-parameter family whose reset thresholds are all determined in `paper.pdf`. The family also gives
(n² − 6)/2 when 4 divides n, and (n² − 10)/2 when n ≡ 2 (mod 4), n ≥ 6.

For odd n the automaton is closely related to the four-letter series of Szykuła and Vorel (arXiv:1604.02879): each of its letters
is a product of two of theirs. Their theorem does not imply this one; see the paper.

## What is checked, and how

| Claim | Check |
|---|---|
| Theorem 1, Theorem 2 and Corollary 3 of the paper, for all n | Formal proof in Lean 4 (`lean/`), standard axioms only, no Mathlib |
| Every formula, table and example in the paper, for small n | `checks/paper_check.py`, a few seconds |
| The largest reset thresholds for n ≤ 10 (Section 8) | `checks/exhaustive.cpp`, a search through all automata |

Run the formal proof with `LEAN=/path/to/lean sh lean/build.sh` (tested with Lean 4.24.0, a few minutes).
The final statements are at the end of `lean/FamI.lean` and `lean/FamW.lean`. The definitions they use are at the top of `lean/FamA.lean`
and `lean/FamW.lean`. The other Python files in `checks/` are older tests of the same results.

## What is not established

- No specialist has reviewed this. The Lean proof can be re-run by anyone; what a reader still has to check is that the
  definitions and final statements in Lean say what the paper claims.
- Novelty rests on a literature search on 22 December 2026. Volkov's survey (arXiv:2508.15655v4, January 2026) lists the value
  (n² − 5)/2 as conjectured and unproved.
- That the automata for odd n are Martyugin's series is a personal communication from Marek Szykuła (December 2026);
  Martyugin's own definition is unpublished.
- The search for n ≤ 10 is a computer search and not part of the Lean proof.

Claude helped substantially with this work.

## Licence

The code, including the Lean proof and the programs in `checks/`, is under the [MIT licence](LICENSE). The paper (`paper.tex`, `paper.pdf`) is not
covered by it.
