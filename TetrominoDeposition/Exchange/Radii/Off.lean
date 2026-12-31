/-
Le Chen. Two clocks agree off a hole exactly when they have the same launches there.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchAxis
import TetrominoDeposition.Shells.ClockLaw.Window

@[expose] public section
noncomputable section

open Set Function
open scoped NNReal

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Horizon Tag splice refill fillAt)

lemma splice_off (b : Horizon) (x y : RecordZ) (p : Tag) (t : ℝ≥0) :
    splice b x y p t = y p (min t (b p)) + splice b x 0 p t := by
  simp [splice]

lemma off_mix (b : Horizon) {x : RecordZ} (hx : Half x) : splice b x 0 = mix 0 b x 0 := by
  funext p t
  rw [mix_apply (a := 0) (fun _ => zero_le)]
  simp [splice, (hx.paths p).1]

lemma off_half (b : Horizon) {x : RecordZ} (hx : Half x) : Half (splice b x 0) := by
  rw [off_mix b hx]
  exact ((simple_of_half hx).mix (fun _ => zero_le) simple_zero
    fun _ q t _ => not_jump_zero q t).half

lemma off_jump (b : Horizon) {x : RecordZ} (hx : Half x) (p : Tag) (t : ℝ≥0) :
    Jump (splice b x 0) p t ↔ b p < t ∧ Jump x p t := by
  rw [off_mix b hx, mix_jump (A := 0) (fun _ => zero_le) (simple_of_half hx) simple_zero]
  by_cases ht : 0 < t
  · by_cases hb : t ≤ b p
    · rw [ite_eq_left ⟨ht, hb⟩]
      exact ⟨fun h => absurd h (not_jump_zero p t), fun h => absurd h.1 (not_lt.2 hb)⟩
    · rw [ite_eq_right fun h => hb h.2]
      exact ⟨fun h => ⟨not_le.1 hb, h⟩, fun h => h.2⟩
  · rw [ite_eq_right fun h => ht h.1]
    exact ⟨fun h => absurd h.1 ht, fun h => absurd h.2.1 ht⟩

lemma off_iff (b : Horizon) {x y : RecordZ} (hx : Half x) (hy : Half y) :
    splice b x 0 = splice b y 0 ↔ ∀ p t, b p < t → (Jump x p t ↔ Jump y p t) := by
  constructor
  · intro h p t ht
    have h1 := off_jump b hx p t
    rw [h, off_jump b hy p t] at h1
    exact ⟨fun k => (h1.2 ⟨ht, k⟩).2, fun k => (h1.1 ⟨ht, k⟩).2⟩
  · intro h
    refine Match.half_ext (off_half b hx) (off_half b hy) fun p t => ?_
    rw [off_jump b hx, off_jump b hy]
    exact and_congr_right fun ht => h p t ht

/-- The time t is outside the hole b at the tag k. -/
def Off (b : Horizon) (t : ℝ) (k : Tag) : Prop := b k < (|t|).toNNReal

theorem refill_iff (b : Horizon) {X Y : AxisZ} (hX : RegularAxis X) (hY : RegularAxis Y) :
    refill b X 0 = refill b Y 0 ↔ ∀ t k, Off b t k → (Launch X t k ↔ Launch Y t k) := by
  obtain ⟨h1, h2⟩ := regular_iff.mp hX
  obtain ⟨k1, k2⟩ := regular_iff.mp hY
  have e : refill b X 0 = refill b Y 0 ↔
      splice b X.1 0 = splice b Y.1 0 ∧ splice b X.2 0 = splice b Y.2 0 := Prod.ext_iff
  rw [e, off_iff b h1 k1, off_iff b h2 k2]
  constructor
  · rintro ⟨g1, g2⟩ t k ht
    rw [launch_jump hX, launch_jump hY]
    split_ifs with h0
    · exact g1 k _ (by rwa [Off, abs_of_pos h0] at ht)
    · exact g2 k _ (by rwa [Off, abs_of_nonpos (not_lt.1 h0)] at ht)
  · intro h
    refine ⟨fun p t ht => ?_, fun p t ht => ?_⟩
    · have h0 : 0 < t := zero_le.trans_lt ht
      have := h t p (by rwa [Off, abs_of_nonneg (NNReal.coe_nonneg t), Real.toNNReal_coe])
      rwa [launch_jump hX, launch_jump hY, ite_eq_left (NNReal.coe_pos.2 h0),
        ite_eq_left (NNReal.coe_pos.2 h0), Real.toNNReal_coe] at this
    · have h0 : ¬ (0:ℝ) < -(t:ℝ) := by simp
      have := h (-t) p (by rwa [Off, abs_neg, abs_of_nonneg (NNReal.coe_nonneg t), Real.toNNReal_coe])
      rwa [launch_jump hX, launch_jump hY, ite_eq_right h0, ite_eq_right h0, neg_neg,
        Real.toNNReal_coe] at this

/-- Filling the hole of X with Y gives Y when they agree off the hole. -/
lemma refill_self (b : Horizon) {X Y : AxisZ} (h : refill b X 0 = refill b Y 0) :
    refill b X Y = Y := by
  have h1 : splice b X.1 0 = splice b Y.1 0 := congrArg Prod.fst h
  have h2 : splice b X.2 0 = splice b Y.2 0 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · funext p t
    change splice b X.1 Y.1 p t = _
    rw [splice_off, h1]
    simp [splice]
  · funext p t
    change splice b X.2 Y.2 p t = _
    rw [splice_off, h2]
    simp [splice]

end TetrominoDeposition.Exchange.Radii
