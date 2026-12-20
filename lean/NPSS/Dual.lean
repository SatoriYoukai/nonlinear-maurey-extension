import NPSS.Defs
import NPSS.Fenchel

/-! The quadratic convexity bound on a space gives the corresponding
smoothness bound on its dual, with the same constant. -/

namespace NPSS

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : ℝ}

private theorem eval_bound (hK : 0 < K) (v : D Y) (u : Y) :
    2 * v u ≤ K ^ 2 * ‖v‖ ^ 2 + K⁻¹ ^ 2 * ‖u‖ ^ 2 := by
  have hv : v u ≤ ‖v‖ * ‖u‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using v.le_opNorm u)
  have ht := two_mul_le_add_sq (K * ‖v‖) (K⁻¹ * ‖u‖)
  rw [mul_assoc, mul_mul_mul_comm K ‖v‖, mul_inv_cancel₀ hK.ne', one_mul,
    mul_pow, mul_pow] at ht
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)).trans ht

theorem dual_smooth (hK : 0 < K) (hc : Convex2 Y K) : Smooth (D Y) K := by
  intro z v
  rw [← le_sub_iff_add_le]
  apply norm_sq_le
  intro a
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  apply norm_sq_le
  intro b
  rw [le_sub_iff_add_le']
  let y := (1 / 2 : ℝ) • (a + b)
  let u := (1 / 2 : ℝ) • (a - b)
  have ha : y + u = a := by unfold y u; module
  have hb : y - u = b := by unfold y u; module
  rw [← ha, ← hb]
  change 2 * (z (y + u) + v (y + u)) - ‖y + u‖ ^ 2 +
    (2 * (z (y - u) - v (y - u)) - ‖y - u‖ ^ 2) ≤ _
  simp only [map_add, map_sub]
  have hz := eval_bound (by norm_num : (0 : ℝ) < 1) z y
  simp only [inv_one, one_pow, one_mul] at hz
  linarith only [hz, eval_bound hK v u, hc y u]

end NPSS
