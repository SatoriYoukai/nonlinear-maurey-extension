import NPSS.Defs
import NPSS.Fenchel

namespace NPSS

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : ℝ}

/-- A unit bidual vector can be approximated by evaluation at a unit vector.
Testing a putative norm gap on a third almost norming vector lets us use
the smoothness bound once, with the two opposite increments. -/
theorem approx_eval (hs : Smooth (D Y) K) (l : D (D Y)) (hl : ‖l‖ = 1)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ y : Y, ‖l - NormedSpace.inclusionInDoubleDual ℝ Y y‖ ≤ (K ^ 2 + 2) * t := by
  have ha : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hb : 1 - t ^ 2 < 1 := sub_lt_self 1 (pow_pos ht 2)
  obtain ⟨z, hz, hlz⟩ := near_norm (z := l) ha (hb.trans_eq hl.symm)
  obtain ⟨y, hy, hzy⟩ := near_norm (z := z) ha (hb.trans_eq hz.symm)
  refine ⟨y, ?_⟩
  by_contra! hgap
  obtain ⟨v, hv, hdiff⟩ := near_norm (by positivity) hgap
  change (K ^ 2 + 2) * t < l v - v y at hdiff
  have hplus : l (z + t • v) ≤ ‖z + t • v‖ := by
    have h := l.le_opNorm (z + t • v)
    rw [hl, one_mul, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hminus : (z - t • v) y ≤ ‖z - t • v‖ := by
    have h := (z - t • v).le_opNorm y
    rw [hy, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hsum : ‖z + t • v‖ + ‖z - t • v‖ ≤ 2 + K ^ 2 * t ^ 2 := by
    have h := hs z (t • v)
    rw [hz, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht] at h
    linarith only [h, sq_nonneg (‖z + t • v‖ - 1), sq_nonneg (‖z - t • v‖ - 1)]
  rw [map_add, map_smul, smul_eq_mul] at hplus
  change z y - t * v y ≤ ‖z - t • v‖ at hminus
  linarith only [hplus, hminus, hsum, hlz, hzy, mul_lt_mul_of_pos_left hdiff ht]

end NPSS
