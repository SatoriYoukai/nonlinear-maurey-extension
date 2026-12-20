import NPSS.Defs

/-! Mixed differences from the two diagonal second differences. -/

namespace NPSS

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S K : ℝ}

private theorem half_norm (x : X) : ‖(1 / 2 : ℝ) • x‖ = ‖x‖ / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- Both diagonals have the same center, so subtracting cancels the center value. -/
theorem rect {G : X × Z → ℝ} (hb : Both S K G) (x y : X) (z : Z) :
    |G (x,z) - G (x,0) - (G (y,z) - G (y,0))| ≤
      (S ^ 2 * ‖x-y‖ ^ 2 + K ^ 2 * ‖z‖ ^ 2) / 2 := by
  let m := (1 / 2 : ℝ) • (x + y)
  let d := (1 / 2 : ℝ) • (x - y)
  let v := (1 / 2 : ℝ) • z
  have hx : m + d = x := by unfold m d; module
  have hy : m - d = y := by unfold m d; module
  have hz : v + v = z := by unfold v; module
  have hp := hb (m,v) (d,v)
  have hn := hb (m,v) (d,-v)
  change |G (m+d,v+v) + G (m-d,v-v) - 2 * G (m,v)| ≤
    S ^ 2 * ‖d‖ ^ 2 + K ^ 2 * ‖v‖ ^ 2 at hp
  change |G (m+d,v + -v) + G (m-d,v - -v) - 2 * G (m,v)| ≤
    S ^ 2 * ‖d‖ ^ 2 + K ^ 2 * ‖-v‖ ^ 2 at hn
  rw [hx, hy, hz, sub_self] at hp
  rw [hx, hy, add_neg_cancel, sub_neg_eq_add, hz, norm_neg] at hn
  calc
    _ = |(G (x,z) + G (y,0) - 2 * G (m,v)) -
        (G (x,0) + G (y,z) - 2 * G (m,v))| := by congr 1; ring
    _ ≤ (S ^ 2 * ‖d‖ ^ 2 + K ^ 2 * ‖v‖ ^ 2) +
        (S ^ 2 * ‖d‖ ^ 2 + K ^ 2 * ‖v‖ ^ 2) :=
      (abs_sub _ _).trans (add_le_add hp hn)
    _ = _ := by
      unfold d v
      rw [half_norm, half_norm]
      ring

private theorem slope_half (g : Z → ℝ) (z : Z) (n : ℕ) :
    slope g z (n + 1) = 2 * slope g ((1 / 2 : ℝ) • z) n := by
  unfold slope
  rw [step_succ, smul_smul, show step n * (1 / 2 : ℝ) = step n / 2 by ring,
    div_div_eq_mul_div]
  ring

/-- At the next dyadic scale split horizontally at the midpoint and halve the
vertical argument. Each subrectangle contributes one quarter before rescaling. -/
theorem slope_mixed {G : X × Z → ℝ} (hb : Both S K G) (x y : X) (z : Z) (n : ℕ) :
    |slope (fun v => G (x,v)) z n - slope (fun v => G (y,v)) z n| ≤
      (S ^ 2 * ‖x-y‖ ^ 2 + K ^ 2 * ‖z‖ ^ 2) / 2 := by
  induction n generalizing x y z with
  | zero => simpa only [slope, step_zero, one_smul, div_one] using rect hb x y z
  | succ n ih =>
    let m := (1 / 2 : ℝ) • (x + y)
    let v := (1 / 2 : ℝ) • z
    have hx : x - m = (1 / 2 : ℝ) • (x - y) := by unfold m; module
    have hy : m - y = (1 / 2 : ℝ) • (x - y) := by unfold m; module
    have h := (abs_sub_le _ (slope (fun w => G (m,w)) v n) _).trans
      (add_le_add (ih x m v) (ih m y v))
    rw [slope_half, slope_half, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [hx, hy]
    unfold v
    rw [half_norm, half_norm]
    exact le_of_eq (by ring)

end NPSS
