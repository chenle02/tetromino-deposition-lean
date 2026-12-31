/-
Le Chen. A common weak shortfall and a fixed penalty on one translated block. Book, Chapter 15
(E:fixed-shortfall).
-/
module

public import TetrominoDeposition.Cell.ScaleShortfallReader
public import TetrominoDeposition.Cell.ScaleShortfallTarget
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Ring.Join.Coins
public import TetrominoDeposition.Ring.ConditionalExit.Band

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace ScaleShortfall

/-- Translate a route to the record as seen from the centre z. -/
lemma weak_bound {n : Counts} {m : Bits} {t : Time} {a b : ℝ} {x y q z : ℤ}
    (hl : ¬ Ring.Lift.onLine t (Ring.exitStarts 0 (1 * b^2), 0, 0) a
      (shift z n) (m ∘ bitShift z))
    (hy : |(y : ℝ) - z| ≤ b^2) (hw : q ∈ weightsAt n (marks m) 0 t x y) :
    (q : ℝ) ≤ a := by
  obtain ⟨cs, hp⟩ := hw
  have hr : Route (shift z n) (marks (m ∘ bitShift z)) 0 (y + -z) (Ioc 0 t) cs (x + -z) q := by
    apply Ring.Join.route_shift (n := shift z n) (b := marks (m ∘ bitShift z)) (-z)
    have hn : shift (-z) (shift z n) = n := by
      funext i
      simp [shift]
    have hm : shiftMarks (-z) (marks (m ∘ bitShift z)) = marks m := by
      funext i
      simp [shiftMarks, marks, bitShift]
    rwa [hn, hm]
  apply le_of_not_gt
  intro hq
  refine hl ⟨y + -z, (cs, x + -z, q), hr, ⟨?_, y + -z, List.mem_cons_self, abs_nonneg _⟩, hq⟩
  rw [Ring.Escape.exitStarts_iff]
  simpa [sub_eq_add_neg] using hy

/-- Give weight θ to the penalty, leaving half the weak deficit. -/
lemma combine {δ θ u b r D : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (he : θ * (u + δ) = δ / 2) (hw : r ≤ -δ * b) (hp : r + D / (2*b) ≤ u*b) :
    r + θ/2 * D / b ≤ -(δ/2) * b := by
  have h₁ := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hθ')
  have h₂ := mul_le_mul_of_nonneg_left hp hθ.le
  rw [show θ/2 * D / b = θ * (D / (2*b)) by ring]
  linarith only [h₁, h₂, congrArg (fun x : ℝ => x*b) he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- The low event for radius one pays the same exceptional probability at every centre. -/
lemma one_block (hm : MarkedClocks α P N M) (t : Time) (z : ℤ)
    {v δ θ u ρ : ℝ} {B : ℝ → ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (he : θ * (u + δ) = δ / 2)
    (hl : ρ ≤ P.real {ω | ¬ Ring.Lift.onLine t (Ring.exitStarts 0 (1 * B t ^ 2), 0, 0)
      (v * (t : ℝ) - δ * B t) (shift z (N ω)) (M ω ∘ bitShift z)})
    (hp : P.real (intervalEvent N M v B t z u) ≤ ρ / 2) :
    ρ / 2 ≤ P.real {ω | fieldOf (N ω) (M ω) ∈ block t v (B t) (δ/2) (θ/2) z} := by
  let E := {ω | fieldOf (N ω) (M ω) ∈ block t v (B t) (δ/2) (θ/2) z}
  let F := intervalEvent N M v B t z u
  have h : ρ ≤ P.real (E ∪ F) := by
    refine hl.trans (real_event_le ?_)
    filter_upwards [regular_ae hm.1] with ω hn
    intro hω
    by_cases hf : ω ∈ F
    · exact Or.inr hf
    left
    intro x y q hy hw
    rw [read_field hn] at hw
    apply combine hθ hθ' he
    · have hq := weak_bound (n := N ω) (m := M ω) (z := z) (b := B t)
        (a := v * (t : ℝ) - δ * B t) hω hy hw
      linarith only [hq]
    · exact le_of_not_gt fun hq => hf ⟨0, bot_le, x, y, q, hy, hw, by simpa using hq⟩
  change ρ / 2 ≤ P.real E
  change P.real F ≤ ρ / 2 at hp
  linarith only [h, measureReal_union_le (μ := P) E F, hp]

end ScaleShortfall

end TetrominoDeposition.Cell
