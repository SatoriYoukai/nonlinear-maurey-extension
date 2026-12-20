import NPSS.Defs

namespace NPSS

variable {X Y : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {B L : ℝ} {A : Set X} {f : A → Y}

/-- Reduce general Lipschitz data to nonempty domains and unit Lipschitz bound. -/
theorem scale_extension (hB : 0 ≤ B)
    (hu : ∀ {A : Set X} {f : A → Y}, A.Nonempty → Data f 1 → Ext f B)
    (hL : 0 ≤ L) (hf : Data f L) : Ext f (B * L) := by
  by_cases ha : A.Nonempty
  · by_cases h0 : L = 0
    · obtain ⟨x, hx⟩ := ha
      let a : A := ⟨x, hx⟩
      refine ⟨fun _ => f a, ?_, ?_⟩
      · intro b
        have h : ‖f a - f b‖ ≤ 0 := by simpa only [h0, zero_mul] using hf a b
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
      · intro u v
        simp [h0]
    · let g : A → Y := fun a => L⁻¹ • f a
      have hg : Data g 1 := by
        intro a b
        change ‖L⁻¹ • f a - L⁻¹ • f b‖ ≤ 1 * ‖(a : X) - (b : X)‖
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL)]
        calc
          _ ≤ L⁻¹ * (L * ‖(a : X) - (b : X)‖) :=
            mul_le_mul_of_nonneg_left (hf a b) (inv_nonneg.mpr hL)
          _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ h0]
      obtain ⟨G, hG, hLip⟩ := hu ha hg
      refine ⟨fun x => L • G x, ?_, ?_⟩
      · intro a
        change L • G (a : X) = f a
        rw [hG a]
        exact smul_inv_smul₀ h0 (f a)
      · intro x y
        change ‖L • G x - L • G y‖ ≤ B * L * ‖x - y‖
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL,
          mul_comm B L, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hLip x y) hL
  · refine ⟨fun _ => 0, fun a => (ha ⟨a.val, a.property⟩).elim, ?_⟩
    intro x y
    simpa only [sub_self, norm_zero] using
      (mul_nonneg (mul_nonneg hB hL) (norm_nonneg (x - y)))

end NPSS
