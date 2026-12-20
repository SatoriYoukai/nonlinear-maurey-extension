import NPSS.Defs
import NPSS.Barrier

namespace NPSS

/- The envelope argument only uses translations in an abelian group. -/
private theorem midpoint_envelope {E ι : Type*} [AddCommGroup E]
    (q : E → ℝ) (l u : ι → E → ℝ) (i₀ : ι)
    (hlu : ∀ i j p, l i p ≤ u j p)
    (hl : ∀ i p d, -q d ≤ l i (p + d) + l i (p - d) - 2 * l i p)
    (hu : ∀ i p d, u i (p + d) + u i (p - d) - 2 * u i p ≤ q d) :
    ∃ G : E → ℝ, (∀ p d, |G (p + d) + G (p - d) - 2 * G p| ≤ q d) ∧
      ∀ i p, l i p ≤ G p ∧ G p ≤ u i p := by
  let C : Set (E → ℝ) := {g | (∀ i p, g p ≤ u i p) ∧
    ∀ p d, -q d ≤ g (p + d) + g (p - d) - 2 * g p}
  have hmem (i : ι) : l i ∈ C := ⟨hlu i, hl i⟩
  let V (p : E) : Set ℝ := (fun g : E → ℝ => g p) '' C
  let G (p : E) := sSup (V p)
  have hsup (p : E) : IsLUB (V p) (G p) := by
    refine isLUB_csSup ⟨l i₀ p, l i₀, hmem i₀, rfl⟩ ⟨u i₀ p, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hg.1 i₀ p
  have hmax (g : E → ℝ) (hg : g ∈ C) (p : E) : g p ≤ G p :=
    (hsup p).1 ⟨g, hg, rfl⟩
  have hupper (i : ι) (p : E) : G p ≤ u i p := by
    apply (hsup p).2
    rintro _ ⟨g, hg, rfl⟩
    exact hg.1 i p
  have hsecond (p d : E) : -q d ≤ G (p + d) + G (p - d) - 2 * G p := by
    have h : G p ≤ (G (p + d) + G (p - d) + q d) / 2 := by
      apply (hsup p).2
      rintro _ ⟨g, hg, rfl⟩
      change g p ≤ _
      linarith only [hg.2 p d, hmax g hg (p + d), hmax g hg (p - d)]
    linarith only [h]
  refine ⟨G, ?_, fun i p => ⟨hmax _ (hmem i) p, hupper i p⟩⟩
  intro p d
  refine abs_le.mpr ⟨hsecond p d, ?_⟩
  -- A translated average is another competitor for the same supremum.
  let H (x : E) := (G (x + d) + G (x - d) - q d) / 2
  have hH : H ∈ C := by
    constructor
    · intro i x
      dsimp only [H]
      linarith only [hupper i (x + d), hupper i (x - d), hu i x d]
    · intro x e
      dsimp only [H]
      rw [show x + e + d = x + d + e by abel,
          show x + e - d = x - d + e by abel,
          show x - e + d = x + d - e by abel,
          show x - e - d = x - d - e by abel]
      linarith only [hsecond (x + d) e, hsecond (x - d) e]
  have h := hmax H hH p
  dsimp only [H] at h
  linarith only [h]

theorem envelope {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S K : ℝ} {A : Set X} {f : A → Y}
    (hX : Smooth X S) (hZ : Smooth (D Y) K) (ha : A.Nonempty) (hf : Data f 1) :
    ∃ G : X × D Y → ℝ, Both S K G ∧
      ∀ (a : A) (z : D Y), |G ((a : X), z) - z (f a)| ≤ ‖z‖ ^ 2 / 2 := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨G, hb, hG⟩ := midpoint_envelope (Q S K) (lower f) (upper f)
    ⟨x, hx⟩ (barrier_le hf) (lower_second hX hZ f) (upper_second hX hZ f)
  refine ⟨G, hb, ?_⟩
  intro a z
  obtain ⟨h₁, h₂⟩ := hG a ((a : X), z)
  simp only [lower, upper, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_add] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

end NPSS
