import NPSS.Defs

namespace NPSS

/-- Optimize the quadratic bound on an additive function. Only the scalar
polynomial needs to be continuous. This also covers zero coefficients. -/
theorem optimize {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S K : ℝ}
    (hS : 0 < S) (hK : 0 < K) {a : ℝ} (ha : 0 ≤ a) {d : Z → ℝ}
    (hadd : ∀ u v, d (u+v) = d u + d v)
    (h : ∀ z, |d z| ≤ (S ^ 2 * a ^ 2 + K ^ 2 * ‖z‖ ^ 2) / 2) :
    ∀ z, |d z| ≤ S * K * a * ‖z‖ := by
  intro z
  have hpoly : ∀ t : ℝ,
      0 ≤ (K ^ 2 * ‖z‖ ^ 2) * (t * t) + (-2 * d z) * t + S ^ 2 * a ^ 2 := by
    refine isClosed_property
      (p := fun t : ℝ =>
        0 ≤ (K ^ 2 * ‖z‖ ^ 2) * (t * t) + (-2 * d z) * t + S ^ 2 * a ^ 2)
      (Rat.denseRange_cast (𝕜 := ℝ)) ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro q
      have hm : d ((q : ℝ) • z) = (q : ℝ) • d z :=
        map_ratCast_smul (AddMonoidHom.mk' d hadd) ℝ ℝ q z
      have hz := (le_abs_self _).trans (h ((q : ℝ) • z))
      rw [hm, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hz
      linear_combination 2 * hz
  have hd := discrim_le_zero hpoly
  unfold discrim at hd
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  linear_combination hd / 4

end NPSS
