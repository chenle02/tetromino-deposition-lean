/-
Le Chen. A clock radius controlling every possible initial site at a fixed age. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureTarget
public import TetrominoDeposition.Endgame.LocalGain
public import TetrominoDeposition.Cell.CountPathClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {α : unitInterval} {t : ℕ} {N : Ω → ℕ}

/-- The search may see extra launches. Only an upper bound on the absolute
starting site is needed. The additive one avoids a zero length interval. -/
structure Covers (P : Measure Ω) (D : LocalData Ω) (t : ℕ) (N : Ω → ℕ) : Prop where
  meas : Measurable N
  exp : ∀ z : ℝ, Integrable (fun w => Real.exp (z * N w)) P
  covers : ∀ᵐ w ∂P, good (D.N w) ∧ 0 < N w ∧
    ∀ p ∈ routes (D.N w) (marks (D.A w)) 0 t 0, |p.2.1| ≤ (N w : ℤ)

lemma exists_cover (hc : MarkedClocks α P D.N D.A) (t : ℕ) :
    ∃ N : Ω → ℕ, Covers P D t N := by
  let k := fun w => cellSearch (D.N w) 0 t 0
  have h := cell_depth hc.1 (show (0 : Time) ≤ t from bot_le) 0
  have hm : AEMeasurable k P := h.2.1
  refine ⟨fun w => hm.mk k w + 1, hm.measurable_mk.add measurable_const, ?_, ?_⟩
  · intro z
    have hi : Integrable (fun w => Real.exp (z * k w)) P := (h.2.2.2.2 z).1
    refine (hi.mul_const (Real.exp z)).congr ?_
    filter_upwards [hm.ae_eq_mk] with w hw
    change Real.exp (z * k w) * Real.exp z = Real.exp (z * ((hm.mk k w + 1 : ℕ) : ℝ))
    rw [← Real.exp_add, hw, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  · filter_upwards [search_event hc.1, hm.ae_eq_mk] with w hw he
    refine ⟨hw.1, Nat.succ_pos _, ?_⟩
    intro p hp
    have hs : p.1.length ≤ k w := short_route hw.2 bot_le hp
    have hx : |p.2.1 - (0:ℤ)| ≤ (p.1.length : ℤ) := (cell_size hp).1
    rw [sub_zero] at hx
    omega

lemma Covers.enlarge (h : Covers P D t N) (r : ℕ) :
    Covers P D t (fun w => max (N w) r) := by
  refine ⟨h.meas.max measurable_const, ?_, ?_⟩
  · intro z
    have hm := h.meas
    refine ((h.exp z).add (integrable_const (Real.exp (z * r)))).mono'
      (by fun_prop) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total (N w) r with hw | hw
    · rw [max_eq_right hw]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [max_eq_left hw]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
  · filter_upwards [h.covers] with w hw
    refine ⟨hw.1, hw.2.1.trans_le (le_max_left ..), fun p hp => (hw.2.2 p hp).trans ?_⟩
    exact_mod_cast le_max_left (N w) r

lemma height_agree {n : Counts} {b : Bits} {s : Time} (hn : good n)
    {X Y : Profile ℝ} (he : ∀ p ∈ routes n (marks b) 0 s 0, X p.2.1 = Y p.2.1) :
    height n b s 0 X = height n b s 0 Y := by
  have key (U V : Profile ℝ) (hu : ∀ p ∈ routes n (marks b) 0 s 0, U p.2.1 = V p.2.1) :
      height n b s 0 U ≤ height n b s 0 V := by
    obtain ⟨p, hp, h⟩ := (full_max hn b s 0 U).1
    rw [← h, Endgame.offer, hu p hp]
    exact (full_max hn b s 0 V).2 (mem_image_of_mem _ hp)
  exact le_antisymm (key X Y he) (key Y X (fun p hp => (he p hp).symm))

end TetrominoDeposition.Endgame.Curvature
