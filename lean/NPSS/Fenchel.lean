import NPSS.Defs

/-! Dual norm estimates on a real normed space. Neither estimate assumes
attainment of the dual norm or completeness of the space. -/

namespace NPSS

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Test the quadratic inequality on the line through each unit vector. -/
theorem norm_sq_le {z : D Y} {b : ℝ}
    (h : ∀ y : Y, 2 * z y - ‖y‖ ^ 2 ≤ b) : ‖z‖ ^ 2 ≤ b := by
  have hb : 0 ≤ b := by simpa using h 0
  apply (Real.le_sqrt (norm_nonneg z) hb).mp
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (f := z) (Real.sqrt_nonneg _) ?_
  intro y hy
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have ht := h ((z y) • y)
  rw [map_smul, smul_eq_mul, norm_smul, hy, mul_one, Real.norm_eq_abs, sq_abs] at ht
  linarith only [ht]

/-- Flip the sign of a unit vector if necessary to approximate the dual norm
from below by a positive value of the functional. -/
theorem near_norm {z : D Y} {a : ℝ} (ha : 0 ≤ a) (h : a < ‖z‖) :
    ∃ y : Y, ‖y‖ = 1 ∧ a < z y := by
  by_contra! hbound
  apply h.not_ge
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (f := z) ha ?_
  intro y hy
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, hbound y hy⟩
  have hneg := hbound (-y) (by rw [norm_neg, hy])
  rw [map_neg] at hneg
  linarith only [hneg]

end NPSS
