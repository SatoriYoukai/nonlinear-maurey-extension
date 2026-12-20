import NPSS.Main

/-! The identity on the real line forces the universal prefactor. -/

namespace NPSS

/-- The upper bound is attained on the real line. -/
theorem sharp_real : e ℝ ℝ = 1 ∧ S₂ ℝ * K₂ ℝ = 1 := by
  have hs : Smooth ℝ 1 := by
    intro x h
    simp only [Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by ring)
  have hk : Convex2 ℝ 1 := by
    intro x h
    simp only [Real.norm_eq_abs, sq_abs, inv_one]
    exact le_of_eq (by ring)
  have hX : ∃ S : ℝ, 0 < S ∧ Smooth ℝ S := ⟨1, zero_lt_one, hs⟩
  have hY : ∃ K : ℝ, 0 < K ∧ Convex2 ℝ K := ⟨1, zero_lt_one, hk⟩
  have hlo : 1 ≤ e ℝ ℝ := by
    apply le_csInf (show {B : ℝ | Loss ℝ ℝ B}.Nonempty from ⟨_, optimal_loss hX hY⟩)
    intro B hB
    let f : ↥(Set.univ : Set ℝ) → ℝ := fun x => x
    have hf : Data f 1 := fun _ _ => by simp [f]
    obtain ⟨F, hF, h⟩ := hB.2 Set.univ f 1 zero_le_one hf
    have hid (x : ℝ) : F x = x := hF ⟨x, Set.mem_univ x⟩
    simpa [hid] using h 1 0
  have hS : S₂ ℝ ≤ 1 :=
    csInf_le (show BddBelow {S : ℝ | 0 < S ∧ Smooth ℝ S} from ⟨0, fun _ h => h.1.le⟩)
      ⟨zero_lt_one, hs⟩
  have hK : K₂ ℝ ≤ 1 :=
    csInf_le (show BddBelow {K : ℝ | 0 < K ∧ Convex2 ℝ K} from ⟨0, fun _ h => h.1.le⟩)
      ⟨zero_lt_one, hk⟩
  have hhi : S₂ ℝ * K₂ ℝ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hS hK (convex_opt hY).1.le zero_le_one
  have he := extension_bound hX hY
  exact ⟨le_antisymm (he.trans hhi) hlo, le_antisymm hhi (hlo.trans he)⟩

end NPSS
