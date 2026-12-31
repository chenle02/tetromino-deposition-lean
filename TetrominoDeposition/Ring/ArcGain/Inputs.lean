/-
Le Chen. The gain with endpoint prices (row 4, unit 4G): the record restarted at a
deterministic time t has the same velocity and the same line inputs (L:rc-box penalty,
L:tt-shortfall, L:rc-join at D = 1) as the record.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Restart
public import TetrominoDeposition.Ring.ConditionalBox.Translate
public import TetrominoDeposition.Ring.ConditionalJoin.Translate
public import TetrominoDeposition.Ring.ConditionalLow.Translate
public import TetrominoDeposition.Cell.FutureRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical Lift Confined

namespace ArcGain

/-- On a good record, the routes of the restarted record in (0,l] are the
routes of the record in (t,t+l]. -/
lemma route_shift {n : Counts} (hn : good n) (k : Cell.Bits) (t l : Time)
    (x y q : ℤ) (cs : List ℤ) :
    Route (shiftCounts t n) (Cell.marks (shiftBits t n k)) 0 x (Ioc 0 l) cs y q ↔
      Route n (Cell.marks k) t x (Ioc t (t + l)) cs y q := by
  have h := (Cell.resume_routes hn t (Cell.marks k)).2 ⟨(0, l), bot_le⟩ x cs y q
  rw [add_zero] at h
  exact h

lemma traceLine_shift {n : Counts} (hn : good n) (k : Cell.Bits) (t l : Time)
    (x y q : ℤ) (V : Set ℤ) :
    traceLine (shiftCounts t n) (shiftBits t n k) 0 (Ioc 0 l) x y q V ↔
      traceLine n k t (Ioc t (t + l)) x y q V := by
  unfold traceLine
  exact exists_congr fun cs => and_congr (route_shift hn k t l x y q cs) Iff.rfl

lemma coe_add_sub (t l : Time) : ((t + l : Time) : ℝ) - (t : ℝ) = (l : ℝ) := by
  push_cast; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {K : Ω → Cell.Bits}

lemma good_ae (hm : MarkedClocks α P N K) : ∀ᵐ ω ∂P, good (N ω) :=
  (Cell.search_event (Cell.cell_inputs hm).1).mono fun _ h => h.1

/-- The restarted record has the same velocity. -/
lemma restart_velocity (hm : MarkedClocks α P N K) (t : Time) :
    Cell.velocity P (fun ω => shiftCounts t (N ω))
      (Cell.marks ∘ fun ω => shiftBits t (N ω) (K ω)) = Cell.velocity P N (Cell.marks ∘ K) := by
  funext u
  have hR := (Cell.markedRestart.2 (Cell.cellLaw α) Ω P N (Cell.marks ∘ K)
    (Cell.cell_inputs hm) t).2
  have hg := Cell.search_event (Cell.cell_inputs hm).1
  unfold Cell.velocity Cell.lineSpeed
  refine congrArg sSup (congrArg Set.range (funext fun m => ?_))
  congr 1
  let w : Cell.Window := Cell.initialWindow ((m + 1 : ℕ) : Time)
  let F : (Cell.Catalogue × Cell.ScoreField) → ℝ := fun p => (p.2 0 w .output u).1
  have hF : Measurable F := by
    unfold F
    exact measurable_fst.comp ((measurable_pi_apply u).comp ((measurable_pi_apply _).comp
      ((measurable_pi_apply w).comp ((measurable_pi_apply 0).comp measurable_snd))))
  have hI := (hR.comp hF).integral_eq
  have e₁ : (fun ω => Cell.scoreFromZero (fun ω => shiftCounts t (N ω))
      (Cell.marks ∘ fun ω => shiftBits t (N ω) (K ω)) .output u 0 ((m + 1 : ℕ) : Time) ω) =ᵐ[P]
      (F ∘ fun ω => (Cell.resumeAt t (N ω, (Cell.marks ∘ K) ω),
        Cell.laterScores t (Cell.scores (N ω) ((Cell.marks ∘ K) ω)))) := by
    filter_upwards [hg] with ω hω
    have hc := Cell.choices_resume hω.1 (Cell.marks (K ω)) t 0 w .output
    change sSup (Cell.pay .output u '' Cell.choices (Cell.elapsed t (N ω))
      (Cell.resumeAt t (N ω, Cell.marks (K ω))).2 0 w .output) =
      sSup (Cell.pay .output u '' Cell.choices (N ω) (Cell.marks (K ω)) 0
        (Cell.moveWindow t w) .output)
    rw [hc]
  rw [integral_congr_ae e₁, hI]
  rfl

/-- The restarted record satisfies the full-duration penalty with the same constants. -/
lemma restart_penalty (hm : MarkedClocks α P N K) {v : ℝ} {B : ℝ → ℝ} {t₀ A c : ℝ}
    (hp : Box.fullPenalty P N K v B t₀ A c) (t : Time) :
    Box.fullPenalty P (fun ω => shiftCounts t (N ω)) (fun ω => shiftBits t (N ω) (K ω))
      v B t₀ A c := by
  intro l hl z u hu
  have hst : t ≤ t + l := le_self_add
  have ht : t₀ ≤ ((t + l : Time) : ℝ) - t := by rw [coe_add_sub]; exact hl
  have h := Box.translated_penalty hm hp hst ht z u hu
  simp only [coe_add_sub] at h
  refine le_of_eq_of_le (measureReal_congr ?_) h
  filter_upwards [good_ae hm] with ω hω
  simp only [Box.bound, NNReal.coe_zero, sub_zero, coe_add_sub]
  exact exists_congr fun x => exists_congr fun y => exists_congr fun q =>
    exists_congr fun cs => and_congr Iff.rfl (and_congr (route_shift hω (K ω) t l x y q cs) Iff.rfl)

/-- The restarted record satisfies the full-duration joins with the same constants. -/
lemma restart_join (hm : MarkedClocks α P N K) {v : ℝ} {B : ℝ → ℝ} {D C p : ℝ}
    (hj : Box.fullJoin P N K v B D C p) (t : Time) :
    Box.fullJoin P (fun ω => shiftCounts t (N ω)) (fun ω => shiftBits t (N ω) (K ω))
      v B D C p := by
  intro l z u hu hl
  have hst : t ≤ t + l := le_self_add
  have ht : C * u ^ p ≤ ((t + l : Time) : ℝ) - t := by rw [coe_add_sub]; exact hl
  have h := Connections.translated_join hm hj hst z u hu ht
  simp only [coe_add_sub] at h
  refine le_of_eq_of_le (measureReal_congr ?_) h
  filter_upwards [good_ae hm] with ω hω
  unfold joins
  refine not_congr (forall₂_congr fun x _ => forall₂_congr fun y _ => ?_)
  exact exists_congr fun q => exists_congr fun V => and_congr Iff.rfl (and_congr Iff.rfl
    (traceLine_shift hω (K ω) t l x y q V))

/-- The restarted record satisfies the line shortfall with the same constants. -/
lemma restart_shortfall (hm : MarkedClocks α P N K) {v : ℝ} {B p : ℝ → ℝ} {δ t₁ : ℝ}
    (hb : Box.lineShortfall P N K v B δ t₁ p) (t : Time) :
    Box.lineShortfall P (fun ω => shiftCounts t (N ω)) (fun ω => shiftBits t (N ω) (K ω))
      v B δ t₁ p := by
  intro D hD l hl
  have hst : t ≤ t + l := le_self_add
  have ht : t₁ ≤ ((t + l : Time) : ℝ) - t := by rw [coe_add_sub]; exact hl
  have h := Shortfall.translated hm hb hD hst ht
  simp only [coe_add_sub] at h
  refine le_of_le_of_eq h (measureReal_congr ?_)
  filter_upwards [good_ae hm] with ω hω
  rw [← Shortfall.blocked_zero]
  unfold Shortfall.blocked
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun q =>
    forall_congr' fun V => imp_congr Iff.rfl (imp_congr (traceLine_shift hω (K ω) t l x y q V).symm
      Iff.rfl)

end ArcGain

end TetrominoDeposition.Ring
