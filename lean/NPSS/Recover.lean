import NPSS.Slope
import NPSS.Additive
import NPSS.Mixed
import NPSS.Optimize

/-! Passing the rectangular inequality to the derivative in the dual variable. -/

open Filter Topology
namespace NPSS

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S K : ℝ}

/-- The limit is additive, agrees with evaluation at the prescribed points,
and satisfies the sharp mixed bound. -/
theorem recover {A : Set X} {f : A → Y} {G : X × D Y → ℝ}
    (hS : 0 < S) (hK : 0 < K) (hb : Both S K G)
    (hG : ∀ (a : A) (z : D Y), |G ((a : X), z) - z (f a)| ≤ ‖z‖ ^ 2 / 2) :
    ∃ d : X → D Y → ℝ,
      (∀ x u v, d x (u + v) = d x u + d x v) ∧
      (∀ (a : A) z, d a z = z (f a)) ∧
      ∀ x y z, |d x z - d y z| ≤ S * K * ‖x - y‖ * ‖z‖ := by
  let g (x : X) (z : D Y) := G (x, z)
  have hs (x : X) : Second K (g x) := by
    intro z v
    simpa [Q, g] using hb (x, z) (0, v)
  choose d hd using fun (x : X) (z : D Y) => slope_exists (hs x) z
  have hadd (x : X) := slope_additive (hs x) (hd x)
  refine ⟨d, hadd, ?_, ?_⟩
  · intro a z
    apply tendsto_nhds_unique (hd a z)
    apply slope_data
    intro t
    simpa [g] using hG a (t • z)
  · intro x y
    apply optimize hS hK (norm_nonneg (x - y)) (d := fun z => d x z - d y z)
    · intro u v
      rw [hadd x, hadd y]
      ring
    · intro z
      exact le_of_tendsto' ((hd x z).sub (hd y z)).abs (slope_mixed hb x y z)

end NPSS
