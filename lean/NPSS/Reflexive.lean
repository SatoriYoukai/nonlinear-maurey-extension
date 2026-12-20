import NPSS.Defs
import NPSS.Approx

/-! Norm approximation gives exact representation since the canonical embedding
of a Banach space has closed range. -/

namespace NPSS

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : ℝ}

theorem represented [CompleteSpace Y] (hs : Smooth (D Y) K) (l : D (D Y)) :
    ∃ y : Y, ∀ z : D Y, l z = z y := by
  by_cases hl : l = 0
  · exact ⟨0, fun z => by simp [hl]⟩
  have hi : Isometry (NormedSpace.inclusionInDoubleDual ℝ Y) := by
    apply Isometry.of_dist_eq
    intro x y
    exact (NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ).dist_map x y
  have he := Isometry.isClosedEmbedding (f := ⇑(NormedSpace.inclusionInDoubleDual ℝ Y)) hi
  have closed := he.isClosed_range
  have mem : NormedSpace.normalize l ∈ Set.range (NormedSpace.inclusionInDoubleDual ℝ Y) := by
    rw [← closed.closure_eq, Metric.mem_closure_range_iff]
    intro ε hε
    have hK : 0 < K ^ 2 + 2 := by positivity
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one (div_pos hε hK))
    obtain ⟨ht₁, htε⟩ := lt_min_iff.mp ht'
    obtain ⟨y, hy⟩ := approx_eval hs (NormedSpace.normalize l)
      (NormedSpace.norm_normalize hl) ht ht₁
    refine ⟨y, ?_⟩
    rw [dist_eq_norm]
    exact hy.trans_lt ((lt_div_iff₀' hK).mp htε)
  obtain ⟨y, hy⟩ := mem
  have h : NormedSpace.inclusionInDoubleDual ℝ Y (‖l‖ • y) = l := by
    rw [map_smul, hy]
    exact NormedSpace.norm_smul_normalize l
  exact ⟨‖l‖ • y, fun z => congrArg (fun u : D (D Y) => u z) h.symm⟩

end NPSS
