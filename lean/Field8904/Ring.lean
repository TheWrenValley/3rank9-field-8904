import Field8904.Fundamental

/-! # The ring of integers `R = ℤ[ω]`, `ω² = a₆ + ω`, of `K = ℚ(√D)` -/

namespace Field8904

open QuadraticAlgebra QuadraticAlgebra.Int

/-- `a₆` of the curve `y² + y = x³ + a₆` (ICARM leaderboard entry #8904). -/
def a6 : ℤ := -3229368123647987255053944240435654342

/-- **C1 (discriminant part).** `D = 4·a₆ + 1`, and this is the discriminant of `ω² = a₆ + ω`. -/
theorem D_eq : D = 4 * a6 + 1 := by decide +kernel
theorem discr_eq : discr a6 1 = D := by decide +kernel

/-- `R = ℤ[ω]` with `ω² = a₆ + ω`, i.e. `ω = (1 + √D)/2`. -/
abbrev R := QuadraticAlgebra ℤ a6 1
/-- `K = ℚ(ω) = ℚ(√D)`. -/
abbrev K := QuadraticAlgebra ℚ (a6 : ℚ) ((1 : ℤ) : ℚ)

theorem not_isSquare_D : ¬ IsSquare D := by
  rintro ⟨r, hr⟩
  have : (0 : ℤ) ≤ r * r := mul_self_nonneg r
  rw [← hr] at this
  exact absurd this (by decide)

instance : Fact (Int.IsFundamentalDiscr (discr a6 1)) := ⟨discr_eq ▸ isFundamentalDiscr_D⟩
instance : Fact (¬ IsSquare (discr a6 1)) := ⟨discr_eq ▸ not_isSquare_D⟩
instance : Fact (¬ IsSquare (discr (a6 : ℚ) ((1 : ℤ) : ℚ))) := ⟨by
  rw [discr_intCast, discr_eq]
  rintro ⟨r, hr⟩
  have : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  rw [← hr] at this
  exact absurd this (by norm_num [D])⟩

/-- **R is the ring of integers of K** (Mathlib: `QuadraticAlgebra.Int.isIntegralClosure_iff`). -/
theorem isIntegralClosure_R : IsIntegralClosure R ℤ K :=
  Int.isIntegralClosure_iff.2 (discr_eq ▸ isFundamentalDiscr_D)

instance : IsIntegralClosure R ℤ K := isIntegralClosure_R

instance : IsDedekindDomain R :=
  IsIntegralClosure.isDedekindDomain ℤ ℚ K R

end Field8904
