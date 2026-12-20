import NPSS.Defs

/-! Convergence of the dyadic difference quotients and their values at data points. -/

namespace NPSS

open Filter Topology

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K : ℝ}

theorem slope_exists {g : Z → ℝ} (hg : Second K g) (z : Z) :
    ∃ r : ℝ, Tendsto (slope g z) atTop (𝓝 r) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_geometric (1 / 2) (K ^ 2 * ‖z‖ ^ 2 / 4) (by norm_num) ?_
  intro n
  change dist (slope g z n) (slope g z (n + 1)) ≤ K ^ 2 * ‖z‖ ^ 2 / 4 * step n
  have hadd : step (n + 1) • z + step (n + 1) • z = step n • z := by
    rw [← add_smul, step_succ, add_halves]
  have h := hg (step (n + 1) • z) (step (n + 1) • z)
  rw [hadd, sub_self, norm_smul, Real.norm_eq_abs, abs_of_pos (step_pos _), step_succ] at h
  rw [Real.dist_eq, slope, slope, step_succ, div_div_eq_mul_div, ← sub_div,
    abs_div, abs_of_pos (step_pos n), div_le_iff₀ (step_pos n)]
  calc
    _ = |g (step n • z) + g 0 - 2 * g ((step n / 2) • z)| := by
      congr 1
      ring
    _ ≤ _ := h
    _ = _ := by ring

theorem slope_data {g : Z → ℝ} {c : ℝ} {z : Z}
    (h : ∀ t : ℝ, |g (t • z) - t * c| ≤ ‖t • z‖ ^ 2 / 2) :
    Tendsto (slope g z) atTop (𝓝 c) := by
  have hzero : g 0 = 0 := by simpa using h 0
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => step n * (‖z‖ ^ 2 / 2)) (fun _ => dist_nonneg) ?_ ?_
  · intro n
    have hn := step_pos n
    have hb := h (step n)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn] at hb
    have heq : slope g z n - c = (g (step n • z) - step n * c) / step n := by
      rw [slope, hzero, sub_zero]
      field_simp
    rw [Real.dist_eq, heq, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    exact hb.trans_eq (by ring)
  · simpa using step_tendsto.mul_const (‖z‖ ^ 2 / 2)

end NPSS
