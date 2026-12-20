import NPSS.Constants
import NPSS.Extend

/-! The nonlinear Maurey extension inequality with the optimal quadratic moduli. -/

noncomputable section
namespace NPSS

/-- Least nonnegative Lipschitz bound on the given data, used for Lipschitz maps. -/
def Lip {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {A : Set X} (f : A → Y) : ℝ := sInf {L : ℝ | 0 ≤ L ∧ Data f L}

/-- A single loss works for all subsets and all nonnegative bounds on the data. -/
def Loss (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (A : Set X) (f : A → Y) (L : ℝ), 0 ≤ L → Data f L → Ext f (B * L)

/-- The extension modulus, used when an admissible loss exists. -/
def e (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y] : ℝ :=
  sInf {B : ℝ | Loss X Y B}

section General

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [Nontrivial X] [Nontrivial Y]

/-- The loss S₂(X) K₂(Y) itself is admissible. -/
theorem optimal_loss (hX : ∃ S : ℝ, 0 < S ∧ Smooth X S)
    (hY : ∃ K : ℝ, 0 < K ∧ Convex2 Y K) :
    Loss X Y (S₂ X * K₂ Y) := by
  obtain ⟨hS, hs⟩ := smooth_opt hX
  obtain ⟨hK, hk⟩ := convex_opt hY
  exact ⟨mul_nonneg hS.le hK.le, fun _ _ _ hL hf => extend hS hK hs hk hL hf⟩

/-- A single map on the entire source agrees with the data and simultaneously
satisfies the exact bound at every pair. -/
theorem extend_optimal (hX : ∃ S : ℝ, 0 < S ∧ Smooth X S)
    (hY : ∃ K : ℝ, 0 < K ∧ Convex2 Y K)
    (A : Set X) (f : A → Y) (hf : ∃ L : ℝ, 0 ≤ L ∧ Data f L) :
    ∃ F : X → Y, (∀ a : A, F a = f a) ∧
      ∀ x y, ‖F x - F y‖ ≤ S₂ X * K₂ Y * Lip f * ‖x - y‖ := by
  obtain ⟨L, hL, h⟩ := hf
  have hopt := data_opt hL h
  exact (optimal_loss hX hY).2 A f (Lip f) hopt.1 hopt.2

/-- NPSS, Section 8, item 4. -/
theorem extension_bound (hX : ∃ S : ℝ, 0 < S ∧ Smooth X S)
    (hY : ∃ K : ℝ, 0 < K ∧ Convex2 Y K) :
    e X Y ≤ S₂ X * K₂ Y :=
  csInf_le (show BddBelow {B : ℝ | Loss X Y B} from ⟨0, fun _ h => h.1⟩)
    (optimal_loss hX hY)

end General

end NPSS
