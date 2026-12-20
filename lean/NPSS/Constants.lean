import NPSS.Defs

/-! Attainment of the three infima in the extension estimate. -/

noncomputable section
namespace NPSS

open Filter Topology

def S₂ (X : Type*) [NormedAddCommGroup X] : ℝ :=
  sInf {s : ℝ | 0 < s ∧ Smooth X s}

def K₂ (Y : Type*) [NormedAddCommGroup Y] : ℝ :=
  sInf {k : ℝ | 0 < k ∧ Convex2 Y k}

-- Continuity only at the infimum suffices, even for the reciprocal in Convex2.
private theorem bound_at_inf {E : Set ℝ} (hne : E.Nonempty) (hb : BddBelow E)
    (f g : ℝ → ℝ) (hf : ContinuousAt f (sInf E)) (hg : ContinuousAt g (sInf E))
    (h : ∀ r ∈ E, f r ≤ g r) : f (sInf E) ≤ g (sInf E) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (csInf_mem_closure hne hb)
  exact le_of_tendsto_of_tendsto (b := 𝓝[E] (sInf E))
    hf.continuousWithinAt hg.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun r hr => h r hr)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

theorem smooth_opt [Nontrivial X] (h : ∃ s : ℝ, 0 < s ∧ Smooth X s) :
    0 < S₂ X ∧ Smooth X (S₂ X) := by
  let E := {s : ℝ | 0 < s ∧ Smooth X s}
  have hne : E.Nonempty := h
  have hmin : ∀ s ∈ E, 1 ≤ s := by
    rintro s ⟨hs, hsm⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hvv := hsm 0 v
    rw [zero_add, zero_sub, norm_neg, norm_zero] at hvv
    apply (one_le_sq_iff₀ hs.le).mp
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    linarith only [hvv]
  refine ⟨zero_lt_one.trans_le (le_csInf hne hmin), ?_⟩
  intro x v
  exact bound_at_inf hne ⟨1, hmin⟩
    (fun _ => ‖x + v‖ ^ 2 + ‖x - v‖ ^ 2) (fun s => 2 * ‖x‖ ^ 2 + 2 * s ^ 2 * ‖v‖ ^ 2)
    continuousAt_const (by fun_prop) (fun _ hr => hr.2 x v)

theorem convex_opt [Nontrivial Y] (h : ∃ k : ℝ, 0 < k ∧ Convex2 Y k) :
    0 < K₂ Y ∧ Convex2 Y (K₂ Y) := by
  let E := {k : ℝ | 0 < k ∧ Convex2 Y k}
  have hne : E.Nonempty := h
  have hmin : ∀ k ∈ E, 1 ≤ k := by
    rintro k ⟨hk, hc⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : Y)
    have hvv := hc 0 v
    rw [zero_add, zero_sub, norm_neg, norm_zero] at hvv
    apply (inv_le_one₀ hk).mp
    apply (sq_le_one_iff₀ (inv_pos.mpr hk).le).mp
    refine le_of_mul_le_mul_right ?_ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
    linarith only [hvv]
  have hp : 0 < sInf E := zero_lt_one.trans_le (le_csInf hne hmin)
  refine ⟨hp, ?_⟩
  intro y v
  exact bound_at_inf hne ⟨1, hmin⟩
    (fun k => 2 * ‖y‖ ^ 2 + 2 * k⁻¹ ^ 2 * ‖v‖ ^ 2) (fun _ => ‖y + v‖ ^ 2 + ‖y - v‖ ^ 2)
    (by fun_prop (disch := exact hp.ne')) continuousAt_const (fun _ hr => hr.2 y v)

theorem data_opt {A : Set X} {f : A → Y} {L : ℝ} (hL : 0 ≤ L) (hf : Data f L) :
    0 ≤ sInf {t : ℝ | 0 ≤ t ∧ Data f t} ∧ Data f (sInf {t : ℝ | 0 ≤ t ∧ Data f t}) := by
  let E := {t : ℝ | 0 ≤ t ∧ Data f t}
  have hne : E.Nonempty := ⟨L, hL, hf⟩
  have hmin : ∀ t ∈ E, 0 ≤ t := fun _ ht => ht.1
  refine ⟨le_csInf hne hmin, ?_⟩
  intro a b
  exact bound_at_inf hne ⟨0, hmin⟩
    (fun _ => ‖f a - f b‖) (fun t => t * ‖(a : X) - (b : X)‖)
    continuousAt_const (by fun_prop) (fun _ ht => ht.2 a b)

end NPSS
