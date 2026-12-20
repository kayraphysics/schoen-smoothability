import Mathlib

/-!
# Local algebra near the double curve

These are the ring identities behind Proposition 3.1 and Proposition 5.1 of the paper.
They are proved unconditionally, in an arbitrary commutative ring `R` with an element `t`
such that `t ^ (k + 1) = 0` and `1 ≤ k`.
-/

namespace SchoenSmoothability

variable {R : Type*} [CommRing R]

/-- If `t ^ (k + 1) = 0` and `1 ≤ k`, then `t ^ k * t ^ k = 0`. -/
theorem tk_mul_tk {k : ℕ} (hk : 1 ≤ k) {t : R} (ht : t ^ (k + 1) = 0) :
    t ^ k * t ^ k = 0 := by
  rw [← pow_add]
  exact pow_eq_zero_of_le (by omega) ht

/-- **Proposition 3.1 (i), the normal form.** If `u x = t^k (h + u H₁ + x H₂)`, then after
replacing `u` by `u - t^k H₂` and `x` by `x - t^k H₁` the product is `t^k h`. -/
theorem normal_form {k : ℕ} (hk : 1 ≤ k) {t u x h H₁ H₂ : R} (ht : t ^ (k + 1) = 0)
    (hux : u * x = t ^ k * (h + u * H₁ + x * H₂)) :
    (u - t ^ k * H₂) * (x - t ^ k * H₁) = t ^ k * h := by
  linear_combination hux + H₁ * H₂ * tk_mul_tk hk ht

/-- **Proposition 3.1 (ii), change of chart.** If `u x = t^k h`, `u' = a u + t^k p` and
`x' = b x + t^k q`, then `u' x' = t^k (a b h + a q u + b p x)`. On the double curve, where
`u = x = 0`, this is the transformation law `h' = a b h` of a section of the tensor product
of the two normal bundles. -/
theorem change_of_chart {k : ℕ} (hk : 1 ≤ k) {t u x h a b p q : R} (ht : t ^ (k + 1) = 0)
    (hux : u * x = t ^ k * h) :
    (a * u + t ^ k * p) * (b * x + t ^ k * q) =
      t ^ k * (a * b * h + a * q * u + b * p * x) := by
  linear_combination a * b * hux + p * q * tk_mul_tk hk ht

/-- Away from the diagonal `x` is invertible, and `u = t^k h / x`. -/
theorem u_eq_of_isUnit {k : ℕ} {t u x y h : R} (hxy : x * y = 1)
    (hux : u * x = t ^ k * h) : u = t ^ k * h * y := by
  linear_combination y * hux - u * hxy

/-- Away from the diagonal, `t u = 0`. -/
theorem t_mul_u {k : ℕ} {t u x y h : R} (ht : t ^ (k + 1) = 0) (hxy : x * y = 1)
    (hux : u * x = t ^ k * h) : t * u = 0 := by
  rw [u_eq_of_isUnit hxy hux]
  linear_combination h * y * ht

/-- Away from the diagonal, `u ^ 2 = 0`. -/
theorem u_sq {k : ℕ} (hk : 1 ≤ k) {t u x y h : R} (ht : t ^ (k + 1) = 0) (hxy : x * y = 1)
    (hux : u * x = t ^ k * h) : u * u = 0 := by
  rw [u_eq_of_isUnit hxy hux]
  linear_combination h * y * (h * y) * tk_mul_tk hk ht

/-- **Proposition 5.1, the polar part.** A transition function has the form
`P + u (β₀ + u β₁ + t β₂)` on the family, and `P' = P + t^k r` on the comparison deformation.
Over the complement of the diagonal the difference is exactly
`t^k (r - h β₀ / x)`: a holomorphic term and a simple pole with coefficient `- h β₀`.
Here `y` is the inverse of `x`. The order `k` does not enter the coefficient. -/
theorem polar_part {k : ℕ} (hk : 1 ≤ k) {t u x y h P P' r β₀ β₁ β₂ : R}
    (ht : t ^ (k + 1) = 0) (hxy : x * y = 1) (hux : u * x = t ^ k * h)
    (hP : P' = P + t ^ k * r) :
    P' - (P + u * (β₀ + u * β₁ + t * β₂)) = t ^ k * (r - h * β₀ * y) := by
  have h1 := u_eq_of_isUnit hxy hux
  have h2 := t_mul_u ht hxy hux
  have h3 := u_sq hk ht hxy hux
  linear_combination hP - β₀ * h1 - β₁ * h3 - β₂ * h2

/-- Two ring homomorphisms that differ by `t^k κ` differ by a derivation: `κ` satisfies the
Leibniz rule after multiplication by `t^k`. This is why the comparison of two deformations
in Proposition 5.1 gives vector fields. -/
theorem leibniz_of_sub {B : Type*} [CommRing B] {k : ℕ} (hk : 1 ≤ k) {t : R}
    (ht : t ^ (k + 1) = 0) (f g : B →+* R) (κ : B → R)
    (hκ : ∀ b, f b - g b = t ^ k * κ b) (b c : B) :
    t ^ k * κ (b * c) = t ^ k * (f b * κ c + f c * κ b) := by
  have h := hκ (b * c)
  rw [map_mul, map_mul] at h
  linear_combination (-1 : R) * h + f b * hκ c + g c * hκ b - t ^ k * κ b * hκ c
    - κ b * κ c * tk_mul_tk hk ht

end SchoenSmoothability
