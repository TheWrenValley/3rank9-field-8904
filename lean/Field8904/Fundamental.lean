import Mathlib

/-! # C2: `D` is a fundamental discriminant

`|D| = 509 · 953 · 82206373673 · 323937608518426412227`. The two small primes are proved by
`norm_num`; the others by Lucas certificates (`Mathlib.Tactic.Primality.prime_of_lucasCheck`),
checked by the kernel. -/

namespace Field8904

open Mathlib.Tactic.Primality

/-- The discriminant. It equals `4 * a6 + 1` for the curve `y^2 + y = x^3 + a6` (see `Main`). -/
def D : ℤ := -12917472494591949020215776961742617367

theorem prime_220933 : Nat.Prime 220933 := by norm_num
theorem prime_49047127 : Nat.Prime 49047127 :=
  prime_of_lucasCheck (a := 5) (factorization := [(2, 1), (3, 1), (37, 1), (220933, 1)])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.prime_two, Nat.prime_three, by norm_num, prime_220933⟩)
    (by decide +kernel)
theorem prime_56496698931523 : Nat.Prime 56496698931523 :=
  prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (17, 1), (23, 1), (491, 1), (49047127, 1)])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.prime_two, Nat.prime_three, by norm_num, by norm_num, by norm_num,
          prime_49047127⟩)
    (by decide +kernel)
theorem prime_2841557969459880809 : Nat.Prime 2841557969459880809 :=
  prime_of_lucasCheck (a := 3) (factorization := [(2, 3), (6287, 1), (56496698931523, 1)])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.prime_two, by norm_num, prime_56496698931523⟩)
    (by decide +kernel)
theorem prime_323937608518426412227 : Nat.Prime 323937608518426412227 :=
  prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (19, 1), (2841557969459880809, 1)])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.prime_two, Nat.prime_three, by norm_num, prime_2841557969459880809⟩)
    (by decide +kernel)
theorem prime_82206373673 : Nat.Prime 82206373673 :=
  prime_of_lucasCheck (a := 3) (factorization := [(2, 3), (347, 1), (1721, 1), (17207, 1)])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨Nat.prime_two, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel)
theorem prime_509 : Nat.Prime 509 := by norm_num
theorem prime_953 : Nat.Prime 953 := by norm_num

theorem natAbs_D : D.natAbs = 509 * 953 * 82206373673 * 323937608518426412227 := by
  decide +kernel

theorem squarefree_D : Squarefree D := by
  rw [← Int.squarefree_natAbs, natAbs_D]
  refine Nat.squarefree_mul_iff.2 ⟨by decide +kernel, Nat.squarefree_mul_iff.2
    ⟨by decide +kernel, Nat.squarefree_mul_iff.2 ⟨by decide +kernel, prime_509.squarefree,
      prime_953.squarefree⟩, prime_82206373673.squarefree⟩, prime_323937608518426412227.squarefree⟩

/-- **C2.** `D` is a fundamental discriminant. -/
theorem isFundamentalDiscr_D : Int.IsFundamentalDiscr D :=
  Int.isFundamentalDiscr_iff_squarefree.2 (Or.inl ⟨by decide +kernel, squarefree_D⟩)

end Field8904
