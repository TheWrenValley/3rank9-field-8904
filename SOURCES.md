# Sources

- **Forms and ideal classes.** D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley 2013, Theorem 7.7: for a negative fundamental discriminant D, the form class group C(D) is isomorphic to the ideal class group of Q(√D). Used only to read the form computations of C3–C4 (Python, PARI) as statements about ideal classes. The Lean proof of C5 works with ideals directly and does not use this theorem.
- **Composition algorithm.** H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer GTM 138, Algorithm 5.4.7 (composition) and 5.4.2 (reduction). Used by `verify/classgroup.py`.
- **Pratt certificates.** V. R. Pratt, "Every prime has a succinct certificate", SIAM J. Comput. 4 (1975) 214–220. Used for C2.
- **Context: elliptic curves and 3-rank.** N. D. Elkies, "Rank of an elliptic curve and 3-rank of a quadratic field via the Burgess bounds", Research in Number Theory 11 (2025), Paper No. 70, https://link.springer.com/article/10.1007/s40993-024-00601-x. Unconditional 3-rank 8.
- **Prior 3-rank 9 field.** Q. Gu, "An imaginary quadratic field of 3-rank at least 9 and the FrontierMath open problem on large ℓ-rank", preprint 2612.01297v1, December 2026. A different field, of discriminant −378299145286766059274522169812658966292, from leaderboard entries #5641/#5643. The field here has |D| about 29.29 times smaller.
- **Class group under GRH (C6).** PARI/GP 2.15.4, `quadclassunit(D)`, which assumes GRH. Used only for C6.
