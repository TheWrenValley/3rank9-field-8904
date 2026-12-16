import Field8904.Sound
import Field8904.Cert

/-! # Classes of the ideals `I(a, t)` in `Cl(R)` -/

namespace Field8904

open QuadraticAlgebra
open scoped nonZeroDivisors

theorem idl_mem_nonZeroDivisors (I : ℤ × ℤ) : idl (gensI I) ∈ (Ideal R)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (gensI_ne_bot I)

/-- The class of `I(a, t) = a ℤ + (t + ω) ℤ`. -/
noncomputable def cls (I : ℤ × ℤ) : ClassGroup R :=
  ClassGroup.mk0 ⟨idl (gensI I), idl_mem_nonZeroDivisors I⟩

theorem cls_mul {J I J' : ℤ × ℤ} {β : R} {γ : ℤ} (h : relB J I J' β γ = true) :
    cls J' = cls J * cls I := by
  obtain ⟨hβ, hγ, he⟩ := relB_sound h
  rw [cls, cls, cls, ← map_mul, eq_comm, ClassGroup.mk0_eq_mk0_iff]
  exact ⟨β, ⟨γ, 0⟩, hβ, hγ, by simpa using he⟩

theorem cls_eq_one_of_fst_eq_one {I : ℤ × ℤ} (h : I.1 = 1) : cls I = 1 := by
  rw [cls, ClassGroup.mk0_eq_one_iff]
  have : idl (gensI I) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have := mem_idl_of_mem (show (⟨I.1, 0⟩ : R) ∈ gensI I by simp [gensI])
    rwa [h] at this
  rw [this]
  exact ⟨1, by simp⟩

theorem D_neg : D < -4 := by decide +kernel

/-- The non-principality criterion: if `1 < k`, `4k < |D|` and `I·conj(I) = (k)`, then
`I = k ℤ + (t + ω) ℤ` is not principal. -/
theorem not_isPrincipal {k t : ℤ} (hk : 1 < k) (hkD : 4 * k < -D)
    (hc : Ideal.span {(⟨k, 0⟩ : R)} =
      idl (gensI (k, t)) * idl [⟨k, 0⟩, star (⟨t, 1⟩ : R)]) :
    ¬ (idl (gensI (k, t))).IsPrincipal := by
  rintro ⟨δ, hδ⟩
  change idl (gensI (k, t)) = Ideal.span {δ} at hδ
  -- conjugate ideal
  have hconj : idl [⟨k, 0⟩, star (⟨t, 1⟩ : R)] = Ideal.span {star δ} := by
    have hmap := congrArg (Ideal.map ((starAlgEquiv : R ≃ₐ[ℤ] R) : R →+* R)) hδ
    rw [idl, Ideal.map_span, Ideal.map_span, Set.image_singleton] at hmap
    simp only [RingHom.coe_coe, starAlgEquiv_apply] at hmap
    rw [← hmap, idl]
    congr 1
    ext x
    simp only [gensI, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
      Set.mem_image, RingHom.coe_coe, starAlgEquiv_apply]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨k, 0⟩, Or.inl rfl, by ext <;> simp [star_mk]⟩
      · exact ⟨⟨t, 1⟩, Or.inr rfl, rfl⟩
    · rintro ⟨y, (rfl | rfl), rfl⟩
      · left; ext <;> simp [star_mk]
      · right; rfl
  rw [hconj, hδ, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton] at hc
  obtain ⟨u, hu⟩ := hc
  have hunit := (QuadraticAlgebra.Int.isUnit_iff_eq_one_or_neg_one (a := a6) (b := 1)
    (by rw [discr_eq]; exact D_neg)).1 u.isUnit
  have hn : (⟨k, 0⟩ : R) * (u : R) = algebraMap ℤ R (norm δ) := by
    rw [hu, algebraMap_norm_eq_mul_star]
  have h4 : 4 * norm δ = (2 * δ.re + δ.im) ^ 2 - D * δ.im ^ 2 := by
    rw [norm_def, D_eq]; ring
  rcases hunit with h1 | h1 <;> rw [h1] at hn
  · -- norm δ = k
    have hnk : norm δ = k := by
      have := congrArg QuadraticAlgebra.re hn
      simpa using this.symm
    by_cases him : δ.im = 0
    · -- δ = ⟨x, 0⟩, then x ∣ 1
      have hmem : (⟨t, 1⟩ : R) ∈ Ideal.span {δ} := by
        rw [← hδ]; exact mem_idl_of_mem (by simp [gensI])
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
      have him1 := congrArg QuadraticAlgebra.im hr
      simp [him] at him1
      have hx : δ.re ∣ 1 := ⟨r.im, by linarith [him1]⟩
      have hx2 : δ.re ^ 2 = 1 := by
        rcases Int.isUnit_iff.1 (isUnit_of_dvd_one hx) with h | h <;> simp [h]
      have : norm δ = δ.re ^ 2 := by rw [norm_def, him]; ring
      omega
    · have : 0 < δ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * δ.re + δ.im)]
  · -- norm δ = -k < 0, impossible
    have hnk : norm δ = -k := by
      have := congrArg QuadraticAlgebra.re hn
      simpa using this.symm
    nlinarith [sq_nonneg (2 * δ.re + δ.im), sq_nonneg δ.im]

end Field8904
