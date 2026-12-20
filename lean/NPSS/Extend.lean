import NPSS.Dual
import NPSS.Envelope
import NPSS.Recover
import NPSS.Reflexive
import NPSS.Scaling

/-! Extension on the whole source space. No completeness of the source is needed. -/

namespace NPSS

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : Set X} {f : A → Y} {S K : ℝ}

/-- Recover a vector from each vertical derivative. One prescribed point
provides the norm bound needed to turn an additive map into a functional. -/
theorem extend_unit (hS : 0 < S) (hK : 0 < K)
    (hX : Smooth X S) (hY : Convex2 Y K)
    (ha : A.Nonempty) (hf : Data f 1) : Ext f (S * K) := by
  have hz := dual_smooth hK hY
  obtain ⟨G, hb, hG⟩ := envelope hX hz ha hf
  obtain ⟨d, hadd, hdata, hdiff⟩ := recover hS hK hb hG
  obtain ⟨u, hu⟩ := ha
  let a : A := ⟨u, hu⟩
  have rep (x : X) : ∃ y : Y, ∀ z : D Y, z y = d x z := by
    have bound (z : D Y) : |d x z| ≤ (S * K * ‖x - (a : X)‖ + ‖f a‖) * ‖z‖ := by
      calc
        _ ≤ |d x z - d a z| + |d a z| := by
          simpa only [sub_add_cancel] using abs_add_le (d x z - d a z) (d a z)
        _ ≤ _ := by
          rw [add_mul, mul_comm ‖f a‖]
          refine add_le_add (hdiff x a z) ?_
          rw [hdata a z, ← Real.norm_eq_abs]
          exact z.le_opNorm (f a)
    obtain ⟨l, hl⟩ := additive_dual (hadd x) bound
    obtain ⟨y, hy⟩ := represented hz l
    exact ⟨y, fun z => (hy z).symm.trans (hl z)⟩
  choose F hF using rep
  refine ⟨F, ?_, ?_⟩
  · intro b
    apply (NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ).injective
    ext z
    exact (hF b z).trans (hdata b z)
  · intro x y
    refine NormedSpace.norm_le_dual_bound ℝ (F x - F y) (by positivity) ?_
    intro z
    rw [map_sub, Real.norm_eq_abs, hF, hF]
    exact hdiff x y z

/-- Exact extension for any admissible smoothness, convexity, and Lipschitz constants. -/
theorem extend {L : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hX : Smooth X S) (hY : Convex2 Y K) (hL : 0 ≤ L) (hf : Data f L) :
    Ext f (S * K * L) :=
  scale_extension (mul_nonneg hS.le hK.le) (fun ha hg => extend_unit hS hK hX hY ha hg) hL hf

end NPSS
