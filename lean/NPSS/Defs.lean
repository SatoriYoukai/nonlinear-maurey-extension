import Mathlib

/-! Quadratic moduli of Banach spaces and the second-difference conditions
used in the midpoint envelope construction. -/

noncomputable section
namespace NPSS

abbrev D (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := StrongDual ℝ E

def Smooth (E : Type*) [NormedAddCommGroup E] (S : ℝ) : Prop :=
  ∀ x h : E, ‖x + h‖ ^ 2 + ‖x - h‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * S ^ 2 * ‖h‖ ^ 2

def Convex2 (E : Type*) [NormedAddCommGroup E] (K : ℝ) : Prop :=
  ∀ y u : E, 2 * ‖y‖ ^ 2 + 2 * K⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ‖y + u‖ ^ 2 + ‖y - u‖ ^ 2

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Q (S K : ℝ) (d : X × Z) : ℝ := S ^ 2 * ‖d.1‖ ^ 2 + K ^ 2 * ‖d.2‖ ^ 2

def Both (S K : ℝ) (G : X × Z → ℝ) : Prop :=
  ∀ p d, |G (p + d) + G (p - d) - 2 * G p| ≤ Q S K d

def Data {A : Set X} (f : A → Y) (L : ℝ) : Prop :=
  ∀ a b : A, ‖f a - f b‖ ≤ L * ‖(a : X) - (b : X)‖

def Ext {A : Set X} (f : A → Y) (B : ℝ) : Prop :=
  ∃ F : X → Y, (∀ a : A, F a = f a) ∧ ∀ x y, ‖F x - F y‖ ≤ B * ‖x - y‖

def step (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

def slope (g : Z → ℝ) (z : Z) (n : ℕ) : ℝ :=
  (g (step n • z) - g 0) / step n

def Second (K : ℝ) (g : Z → ℝ) : Prop :=
  ∀ z v, |g (z + v) + g (z - v) - 2 * g z| ≤ K ^ 2 * ‖v‖ ^ 2

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_succ (n : ℕ) : step (n + 1) = step n / 2 := by
  unfold step
  rw [pow_succ]
  ring

theorem step_zero : step 0 = 1 := pow_zero _

open Filter Topology in
theorem step_tendsto : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end NPSS
