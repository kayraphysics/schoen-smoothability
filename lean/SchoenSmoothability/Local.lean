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

/-! ### The difference of two comparison maps

Let `f, g : B → R` be ring homomorphisms that agree modulo `t^k`. Flatness of the deformation
enters through the hypothesis `flat`: if `t^k r = 0`, then `r` is a multiple of `t`. Then
`f - g = t^k D` for a unique map `D : B → R/(t)`. It is a derivation that kills the parameter,
so it is a vector field on the central fibre, and these vector fields satisfy the cocycle rule.
This is the first step in the proof of Proposition 5.1. -/

section Difference

variable {B : Type*} [CommRing B] {k : ℕ} {t : R}

/-- The map `D` with `f - g = t^k D`, with values in `R/(t)`. -/
noncomputable def difference (f g : B →+* R) (hfg : ∀ b, ∃ c, f b - g b = t ^ k * c) :
    B → R ⧸ Ideal.span {t} :=
  fun b => Ideal.Quotient.mk _ (hfg b).choose

/-- `D b` is computed by any `c` with `f b - g b = t^k c`. In particular `D` is unique. -/
theorem difference_eq (flat : ∀ r : R, t ^ k * r = 0 → r ∈ Ideal.span {t}) (f g : B →+* R)
    (hfg : ∀ b, ∃ c, f b - g b = t ^ k * c) {b : B} {c : R} (h : f b - g b = t ^ k * c) :
    difference f g hfg b = Ideal.Quotient.mk _ c := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (flat _ ?_)
  linear_combination h - (hfg b).choose_spec

theorem difference_add (flat : ∀ r : R, t ^ k * r = 0 → r ∈ Ideal.span {t}) (f g : B →+* R)
    (hfg : ∀ b, ∃ c, f b - g b = t ^ k * c) (a b : B) :
    difference f g hfg (a + b) = difference f g hfg a + difference f g hfg b := by
  obtain ⟨c, hc⟩ := hfg a
  obtain ⟨d, hd⟩ := hfg b
  rw [difference_eq flat f g hfg hc, difference_eq flat f g hfg hd, ← map_add]
  refine difference_eq flat f g hfg ?_
  rw [map_add, map_add]
  linear_combination hc + hd

/-- The Leibniz rule. -/
theorem difference_mul (hk : 1 ≤ k) (ht : t ^ (k + 1) = 0)
    (flat : ∀ r : R, t ^ k * r = 0 → r ∈ Ideal.span {t}) (f g : B →+* R)
    (hfg : ∀ b, ∃ c, f b - g b = t ^ k * c) (a b : B) :
    difference f g hfg (a * b) =
      Ideal.Quotient.mk _ (f a) * difference f g hfg b +
        Ideal.Quotient.mk _ (f b) * difference f g hfg a := by
  obtain ⟨c, hc⟩ := hfg a
  obtain ⟨d, hd⟩ := hfg b
  rw [difference_eq flat f g hfg hc, difference_eq flat f g hfg hd, ← map_mul, ← map_mul,
    ← map_add]
  refine difference_eq flat f g hfg ?_
  rw [map_mul, map_mul]
  linear_combination f a * hd + g b * hc - t ^ k * c * hd - c * d * tk_mul_tk hk ht

/-- `D` kills multiples of the parameter, so it is a derivation of the central fibre. -/
theorem difference_param_mul (ht : t ^ (k + 1) = 0)
    (flat : ∀ r : R, t ^ k * r = 0 → r ∈ Ideal.span {t}) (f g : B →+* R)
    (hfg : ∀ b, ∃ c, f b - g b = t ^ k * c) {s : B} (hf : f s = t) (hg : g s = t) (b : B) :
    difference f g hfg (s * b) = 0 := by
  obtain ⟨c, hc⟩ := hfg b
  rw [← map_zero (Ideal.Quotient.mk (Ideal.span {t}))]
  refine difference_eq flat f g hfg ?_
  rw [map_mul, map_mul, hf, hg]
  linear_combination t * hc + c * ht

/-- The cocycle rule `κ_ij + κ_jl = κ_il`. -/
theorem difference_cocycle (flat : ∀ r : R, t ^ k * r = 0 → r ∈ Ideal.span {t})
    (f g h : B →+* R) (hfg : ∀ b, ∃ c, f b - g b = t ^ k * c)
    (hgh : ∀ b, ∃ c, g b - h b = t ^ k * c) (hfh : ∀ b, ∃ c, f b - h b = t ^ k * c) (b : B) :
    difference f g hfg b + difference g h hgh b = difference f h hfh b := by
  obtain ⟨c, hc⟩ := hfg b
  obtain ⟨d, hd⟩ := hgh b
  rw [difference_eq flat f g hfg hc, difference_eq flat g h hgh hd, ← map_add]
  refine (difference_eq flat f h hfh ?_).symm
  linear_combination hc + hd

end Difference

end SchoenSmoothability
