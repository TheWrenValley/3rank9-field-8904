# An imaginary quadratic field whose class group contains (Z/3)^9

**Result.** Let D = −12917472494591949020215776961742617367. The class group of Q(√D) contains a subgroup isomorphic to (Z/3)⁹. In particular the 3-rank of Cl(Q(√D)) is at least 9. This holds unconditionally (no GRH).

**Where it comes from.** D = 4·a₆ + 1 for the elliptic curve y² + y = x³ + a₆, with a₆ = −3229368123647987255053944240435654342. This curve and 18 rational points on it were posted by the user wgxli to the ICARM Elliptic Curve Rank Leaderboard as entry #8904 on 10 Dec 2026. Each point gives a binary quadratic form of discriminant D whose class has order 3. Nine of these classes are independent. See CLAIMS.md for the exact statements and PROVENANCE.md for what is whose.

**Why this exists.** This is my first public repository. I built it to learn how to lock one computational result down completely: a precise statement, a machine-checked proof in Lean, independent checks, pinned data, and a clear line between what is mine and what is not. The curve is not mine. It was posted publicly by wgxli on the ICARM leaderboard; A scan of the leaderboard's newer Mordell curves, using the same approach as Gu (preprint 2612.01297), showed that the field it defines has 3-rank 9, and I set out to certify that properly. This repository claims no record and no priority. If you find an error or a gap, please open an issue.

## Check it

| Command | Runs | Needs | Time |
|---|---|---|---|
| `make check` | data hashes, `verify/classgroup.py`, `verify/fundamental.py`, `verify/check.gp` | Python 3, PARI/GP ≥ 2.15 | seconds |
| `make lean` | builds `lean/` and checks the main theorem's axioms are only `propext`, `Classical.choice`, `Quot.sound` (`lean/CheckAxioms.lean`) | elan; downloads Lean 4.37.0 and Mathlib v4.37.0's cache | about an hour (two cores) |
| `make all` | both | both | about an hour |
| `make grh` | C6: the full class group, **assuming GRH** (`verify/grh_classgroup.gp`) | PARI/GP | seconds |

`make check` does **not** build Lean. Every step must exit with status 0 **and** print its PASS line; otherwise `make` stops with an error. The Python checkers use explicit checks, not `assert`, and refuse to run under `python -O`. The PARI script turns any error into exit status 1.

| Checker | Claims |
|---|---|
| `verify/classgroup.py` (Python 3, no packages) | C1, C3, C4 |
| `verify/fundamental.py` (Python 3, no packages) | C2 |
| `verify/check.gp` (PARI/GP) | C1–C4 |
| `lean/` | C1 (the nine points used), C2, C3a, C5 |
| `verify/grh_classgroup.gp` (PARI/GP) | C6 (assuming GRH) |
| `paper/field_8904.pdf` | the write-up (LaTeX source alongside) |

Every checker reads the curve and points from `data/`. `data/SHA256SUMS` pins those files; `SHA256SUMS_CODE.txt` pins the code and the paper.

## Lean

`lean/Field8904/Main.lean` proves, as one theorem (`classGroup_contains_Z3_pow_9`):

- Z[(1+√D)/2] is the integral closure of Z in Q(√D), i.e. its ring of integers;
- D is a fundamental discriminant;
- there is an injective group homomorphism (Z/3)⁹ → Cl(Z[(1+√D)/2]).

The proof works with ideals directly, so it needs no theorem relating forms to ideals. Unverified code finds the reduced ideals and the multipliers. Each relation is then checked as an exact identity in the ring, and only those checks enter the proof.

**Trust boundary.** Everything is checked by the Lean kernel. `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`: there is no `native_decide` and no trust in the compiler. The table of 3⁹ reduced ideals is literal data (`TableData.lean`); its 19,683 per-entry checks run as `decide +kernel` in 81 × 27 pieces of 9 entries (`Chk/`, glued in `Chunks.lean`), only to keep memory low. A full build takes roughly an hour on two cores.

## Scope

- Claimed: (Z/3)⁹ ⊂ Cl(Q(√D)), so the 3-rank is at least 9.
- Assuming GRH only (C6, not used in the proof): the class group is Z/139680791499510 × (Z/6)² × (Z/3)⁶, so the 3-rank is exactly 9. This ties the 3-rank of Gu's field (preprint 2612.01297) with |D| about 29 times smaller; it is not a new record.
- Not claimed: anything about the rank of the curve.
- Not claimed: priority. Novelty has not been established (see CLAIMS.md, Status).

— The Wren (thewrenvalley@gmail.com)
Computations and drafting assisted by Codex (OpenAI) and Claude (Anthropic).
Every claim is checked by the scripts in verify/ or proved in lean/; see CLAIMS.md.
