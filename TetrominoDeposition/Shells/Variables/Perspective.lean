/-
Le Chen. Perspective identities and dual comparisons. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Scales

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

namespace Shape.Valid
variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ h t p x y : ℝ}
  (f : F.Valid S v B₀)
include f

lemma price (hh : 0 ≤ h) (x : ℝ) (hp : p ∈ Icc (-F.slope) F.slope) :
    p*x - h*kappa v p ≤ F.Φ h x :=
  (f.dual _ _ hh).1 ⟨p,hp,rfl⟩

lemma test (hh : 0 ≤ h) {z : ℝ}
    (g : ∀ p ∈ Icc (-F.slope) F.slope, p*x - h*kappa v p ≤ z) :
    F.Φ h x ≤ z := by
  apply (f.dual _ _ hh).2
  rintro _ ⟨p,hp,rfl⟩
  exact g p hp

lemma subadd (hh : 0 ≤ h) (ht : 0 ≤ t) (x y : ℝ) :
    F.Φ (h+t) (x+y) ≤ F.Φ h x + F.Φ t y := by
  apply f.test (add_nonneg hh ht)
  intro p hp
  linarith [f.price hh x hp, f.price ht y hp]

lemma at_origin (hh : 0 ≤ h) : F.Φ h 0 = 0 := by
  have hm := f.decreasing _ _ 0 le_rfl hh
  rw [f.at_zero, abs_zero, mul_zero] at hm
  exact hm.antisymm (f.nonneg _ _ hh)

lemma at_speed (hh : 0 ≤ h) (s : ℝ) : F.Φ h (s*h) = h * F.Φ 1 s := by
  rcases hh.eq_or_lt with h0|hh
  · rw [← h0,mul_zero,zero_mul,f.at_origin le_rfl]
  apply le_antisymm
  · apply f.test hh.le
    intro p hp
    linarith [mul_le_mul_of_nonneg_left (f.price zero_le_one s hp) hh.le]
  · rw [mul_comm, ← le_div_iff₀ hh]
    apply f.test zero_le_one
    intro p hp
    rw [le_div_iff₀ hh]
    linarith [f.price hh.le (s*h) hp]

lemma at_ratio (hh : 0 < h) (x : ℝ) : F.Φ h x = h * F.Φ 1 (x/h) := by
  simpa only [div_mul_cancel₀ _ hh.ne'] using f.at_speed hh.le (x/h)

lemma mono_speed (he : ∀ p, v (-p) = v p) (hh : 0 ≤ h) (hxy : |x| ≤ |y|) :
    F.Φ h x ≤ F.Φ h y := by
  apply f.test hh
  intro p hp
  have h : p*x ≤ |p*y| := (le_abs_self _).trans (by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
  rcases le_total 0 (p*y) with ha|ha
  · rw [abs_of_nonneg ha] at h
    linarith [f.price hh y hp]
  · rw [abs_of_nonpos ha] at h
    have hm := f.price (p := -p) hh y ⟨by linarith [hp.2],by linarith [hp.1]⟩
    rw [show kappa v (-p) = kappa v p by simp [kappa, he]] at hm
    linarith

/-- In a degenerate time slice the same supporting inequality follows
by continuity in duration. -/
lemma support_all {s m : ℝ} (hs : ∀ u, F.Φ 1 s + m*(u-s) ≤ F.Φ 1 u)
    (hh : 0 ≤ h) (x : ℝ) :
    h * F.Φ 1 s + m * (x - h*s) ≤ F.Φ h x := by
  have hp : ∀ t > 0, t * F.Φ 1 s + m * (x - t*s) ≤ F.Φ t x := by
    intro t ht
    rw [f.at_ratio ht x]
    have h1 := mul_le_mul_of_nonneg_left (hs (x/t)) ht.le
    rw [mul_add, mul_left_comm t m, mul_sub, mul_div_cancel₀ _ ht.ne'] at h1
    exact h1
  rcases hh.eq_or_lt with rfl|h'
  · simp only [zero_mul, sub_zero, zero_add]
    have hu : ∀ t > (0:ℝ), m*x ≤ F.Φ 0 x + (m*s - F.Φ 1 s) * t := by
      intro t ht
      linarith [hp t ht, f.decreasing 0 t x le_rfl ht.le]
    have hl : Tendsto (fun t => F.Φ 0 x + (m*s - F.Φ 1 s) * t)
        (nhdsWithin 0 (Ioi 0)) (nhds (F.Φ 0 x)) := by
      have hh' : ContinuousWithinAt (fun t : ℝ => F.Φ 0 x + (m*s - F.Φ 1 s)*t)
          (Ioi 0) 0 := continuousWithinAt_const.add (continuousWithinAt_const.mul continuousWithinAt_id)
      simpa using hh'.tendsto
    exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono hu)
  · exact hp h h'

end Shape.Valid

end TetrominoDeposition.Shells.Variables
