import Mathlib

/-!
# The explicit example in genus 3 (Section 8)

For a smooth plane quartic `f = x⁴ + x² q(y, z) + r(y, z)` the 1-forms that come from the
abelian surface are `y` and `z`, and the obstruction is non-zero because `x² · x = x³` is not
in the ideal `(y, z)` of the coordinate ring `ℂ[x, y, z] / (f)`. This last fact is proved here
without hypotheses on the geometry. That it computes the obstruction is proved in the paper.

The variables are `x = X 0`, `y = X 1`, `z = X 2`.
-/

open MvPolynomial

namespace SchoenSmoothability

/-- **Proposition 8.1 (iii), the algebraic core.** If `q` and `r` lie in the ideal `(y, z)`
(for instance, if they are forms of positive degree in `y` and `z`), then `x³` does not lie in
the ideal `(y, z, f)` with `f = x⁴ + x² q + r`. -/
theorem cube_not_mem (q r : MvPolynomial (Fin 3) ℂ)
    (hq : q ∈ Ideal.span {(X 1 : MvPolynomial (Fin 3) ℂ), X 2})
    (hr : r ∈ Ideal.span {(X 1 : MvPolynomial (Fin 3) ℂ), X 2}) :
    (X 0 : MvPolynomial (Fin 3) ℂ) ^ 3 ∉
      Ideal.span {(X 1 : MvPolynomial (Fin 3) ℂ), X 2, X 0 ^ 4 + X 0 ^ 2 * q + r} := by
  -- restrict to the line `y = z = 0`
  let φ : MvPolynomial (Fin 3) ℂ →+* Polynomial ℂ :=
    eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]
  have h0 : φ (X 0) = Polynomial.X := by simp [φ]
  have h1 : φ (X 1) = 0 := by simp [φ]
  have h2 : φ (X 2) = 0 := by simp [φ]
  have hker : ∀ p ∈ Ideal.span {(X 1 : MvPolynomial (Fin 3) ℂ), X 2}, φ p = 0 := by
    intro p hp
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hp
    simp [h1, h2]
  intro h
  have hle : Ideal.span {(X 1 : MvPolynomial (Fin 3) ℂ), X 2, X 0 ^ 4 + X 0 ^ 2 * q + r} ≤
      (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ 4}).comap φ := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl | rfl)
    · simp [h1]
    · simp [h2]
    · have h4 : φ (X 0 ^ 4 + X 0 ^ 2 * q + r) = Polynomial.X ^ 4 := by
        rw [map_add, map_add, map_mul, map_pow, map_pow, h0, hker q hq, hker r hr, mul_zero,
          add_zero, add_zero]
      rw [SetLike.mem_coe, Ideal.mem_comap, h4]
      exact Ideal.mem_span_singleton_self _
  have h3 := hle h
  rw [Ideal.mem_comap, map_pow, h0, Ideal.mem_span_singleton] at h3
  exact absurd ((pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X).1 h3) (by norm_num)

/-- The Fermat quartic `x⁴ + y⁴ + z⁴`. -/
theorem cube_not_mem_fermat :
    (X 0 : MvPolynomial (Fin 3) ℂ) ^ 3 ∉
      Ideal.span {(X 1 : MvPolynomial (Fin 3) ℂ), X 2, X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4} := by
  have h := cube_not_mem 0 (X 1 ^ 4 + X 2 ^ 4) (zero_mem _)
    (Ideal.mem_span_pair.2 ⟨X 1 ^ 3, X 2 ^ 3, by ring⟩)
  simpa [add_assoc] using h

end SchoenSmoothability
