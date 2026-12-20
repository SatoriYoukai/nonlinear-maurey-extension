import NPSS.Defs

/-! The dyadic limit satisfies the midpoint identity. A norm bound upgrades
the resulting additive map to a member of the real dual. -/

open Filter Topology

namespace NPSS

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K : ℝ}

private theorem slope_second {g : Z → ℝ} (hg : Second K g) (x y : Z) (n : ℕ) :
    |slope g (x + y) n + slope g (x - y) n - 2 * slope g x n| ≤
      step n * (K ^ 2 * ‖y‖ ^ 2) := by
  have hb := hg (step n • x) (step n • y)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (step_pos n)] at hb
  have he : slope g (x + y) n + slope g (x - y) n - 2 * slope g x n =
      (g (step n • x + step n • y) + g (step n • x - step n • y) -
        2 * g (step n • x)) / step n := by
    simp only [slope, smul_add, smul_sub]
    ring
  rw [he, abs_div, abs_of_pos (step_pos n), div_le_iff₀ (step_pos n)]
  exact hb.trans_eq (by ring)

theorem slope_additive {g d : Z → ℝ} (hg : Second K g)
    (hd : ∀ z, Tendsto (slope g z) atTop (𝓝 (d z))) (u v : Z) :
    d (u+v) = d u + d v := by
  have hzero : d 0 = 0 := by
    have ht := hd 0
    rw [show slope g 0 = fun _ => 0 by funext n; simp [slope]] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hmid (x y : Z) : d (x + y) + d (x - y) = 2 * d x := by
    have h := le_of_tendsto_of_tendsto'
      (((hd (x + y)).add (hd (x - y))).sub ((hd x).const_mul 2)).abs
      (step_tendsto.mul_const (K ^ 2 * ‖y‖ ^ 2)) (slope_second hg x y)
    rw [zero_mul, abs_nonpos_iff, sub_eq_zero] at h
    exact h
  have hdouble (x : Z) : d (x + x) = 2 * d x := by
    simpa only [sub_self, hzero, add_zero] using hmid x x
  have h := hmid (u + v) (u - v)
  rw [show u + v + (u - v) = u + u by abel,
      show u + v - (u - v) = v + v by abel, hdouble, hdouble] at h
  linarith only [h]

theorem additive_dual {d : Z → ℝ} (hadd : ∀ u v, d (u+v) = d u + d v)
    {C : ℝ} (h : ∀ z, |d z| ≤ C * ‖z‖) : ∃ l : D Z, ∀ z, l z = d z := by
  let f : Z →+ ℝ :=
    { toFun := d
      map_zero' := by simpa using (h 0)
      map_add' := hadd }
  have hc : Continuous f := by
    apply AddMonoidHomClass.continuous_of_bound f C
    intro z
    rw [Real.norm_eq_abs]
    exact h z
  exact ⟨f.toRealLinearMap hc, fun _ => rfl⟩

end NPSS
