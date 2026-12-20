import NPSS.Defs

/-! Quadratic barriers for unit Lipschitz data. -/

noncomputable section
namespace NPSS

variable {X Y : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S K : ℝ} {A : Set X} {f : A → Y}

def upper (f : A → Y) (a : A) (p : X × D Y) : ℝ :=
  p.2 (f a) + (‖p.1 - (a : X)‖ ^ 2 + ‖p.2‖ ^ 2) / 2

def lower (f : A → Y) (a : A) (p : X × D Y) : ℝ :=
  p.2 (f a) - (‖p.1 - (a : X)‖ ^ 2 + ‖p.2‖ ^ 2) / 2

theorem barrier_le (hf : Data f 1) (a b : A) (p : X × D Y) :
    lower f a p ≤ upper f b p := by
  have ht : ‖f a - f b‖ ≤ ‖p.1 - (a : X)‖ + ‖p.1 - (b : X)‖ := by
    apply (hf a b).trans
    rw [one_mul, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm p.1 (a : X)]
    exact dist_triangle _ _ _
  have he : p.2 (f a) - p.2 (f b) ≤ ‖p.2‖ * (‖p.1 - (a : X)‖ + ‖p.1 - (b : X)‖) := by
    rw [← map_sub]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (p.2.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
  unfold lower upper
  linarith only [he, sq_nonneg (‖p.2‖ - ‖p.1 - (a : X)‖),
    sq_nonneg (‖p.2‖ - ‖p.1 - (b : X)‖)]

theorem upper_second (hX : Smooth X S) (hZ : Smooth (D Y) K)
    (f : A → Y) (a : A) (p d : X × D Y) :
    upper f a (p + d) + upper f a (p - d) - 2 * upper f a p ≤ Q S K d := by
  simp only [upper, Q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rw [show p.1 + d.1 - (a : X) = p.1 - (a : X) + d.1 by abel,
    show p.1 - d.1 - (a : X) = p.1 - (a : X) - d.1 by abel,
    show (p.2 + d.2) (f a) = p.2 (f a) + d.2 (f a) by rfl,
    show (p.2 - d.2) (f a) = p.2 (f a) - d.2 (f a) by rfl]
  linarith only [hX (p.1 - (a : X)) d.1, hZ p.2 d.2]

theorem lower_second (hX : Smooth X S) (hZ : Smooth (D Y) K)
    (f : A → Y) (a : A) (p d : X × D Y) :
    -Q S K d ≤ lower f a (p + d) + lower f a (p - d) - 2 * lower f a p := by
  simp only [lower, Q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  rw [show p.1 + d.1 - (a : X) = p.1 - (a : X) + d.1 by abel,
    show p.1 - d.1 - (a : X) = p.1 - (a : X) - d.1 by abel,
    show (p.2 + d.2) (f a) = p.2 (f a) + d.2 (f a) by rfl,
    show (p.2 - d.2) (f a) = p.2 (f a) - d.2 (f a) by rfl]
  linarith only [hX (p.1 - (a : X)) d.1, hZ p.2 d.2]

end NPSS
