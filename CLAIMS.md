# Claims

D = −12917472494591949020215776961742617367, K = Q(√D).

| # | Claim | Status |
|---|---|---|
| C1 | D = 4·a₆ + 1 for the curve in `data/`, and all 18 listed points satisfy y² + y = x³ + a₆. | CHECKED (Python, PARI); PROVED in Lean for D and for the 9 points used (`D_eq`, `points_checked`) |
| C2 | \|D\| = 509 · 953 · 82206373673 · 323937608518426412227, four distinct primes, and D ≡ 1 (mod 4). Hence D is a fundamental discriminant and the ring of integers of K is Z[(1+√D)/2]. | PROVED in Lean (`isFundamentalDiscr_D`, Lucas certificates checked by the kernel; `isIntegralClosure_R`); also CHECKED (Python, PARI) |
| C3a | For each of the 9 points used, (m, n, d) as in the paper: I(m,t)³ = (n + d³ω̄), an explicit principal ideal. | PROVED in Lean (`gen_cube`) |
| C3 | A point (m/d², n/d³) gives the primitive form (m, B, (B²−D)/4m) of discriminant D, with gcd(m, d) = 1 and B the odd integer, unique modulo 2m, such that B·d³ ≡ 2n + d³ (mod m) when m is odd, and B·d³ ≡ 2n + d³ (mod 2m) when m is even (then d is odd). For each of the 18 points, the class of this form has order exactly 3. | CHECKED (Python, PARI). For the 9 points used, Lean proves the same for the corresponding ideal classes g i = [I(m, t)]: `g_pow_three` gives g i³ = 1, and `main` (Ψ is injective and sends the i-th basis vector to g i) gives g i ≠ 1 |
| C4 | Nine of these 18 classes generate a subgroup of order 3⁹ = 19683 in the form class group of discriminant D. | CHECKED (Python, PARI) |
| C5 | (Z/3)⁹ embeds in the class group of the ring of integers Z[(1+√D)/2] of K. | PROVED in Lean (`classGroup_contains_Z3_pow_9`), working with ideals directly, so no forms-to-ideals theorem is needed |
| C6 | Assuming GRH: h(D) = 3665782692113140440 and Cl(D) ≅ Z/139680791499510 × Z/6 × Z/6 × (Z/3)⁶, so the 3-rank is exactly 9. Unconditionally only ≥ 9 is claimed (C5). | COMPUTED assuming GRH (PARI `quadclassunit`, `verify/grh_classgroup.gp`, `make grh`); not part of `make check` |

## Status

- Lean: done. `lean/Field8904/Main.lean`, theorem `classGroup_contains_Z3_pow_9`. Trust boundary: see README.
- Novelty: not established. As of 16 Dec 2026: zbMATH and the Epoch FrontierMath open-problem page list 3-rank 8 as the record (Elkies, 2025). The only other 3-rank-9 field found is Gu's (preprint 2612.01297, from leaderboard entries #5641/#5643); this field is a second example with |D| about 29 times smaller, and C6 shows (under GRH) that its 3-rank is exactly 9, so it is not a new record. No source found contains this D. MathSciNet not checked.
