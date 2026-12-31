/- Le Chen. T:sh-order, I14d, J1. On good clocks the two best totals of the bar have
measurable models. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightMatchTarget
public import TetrominoDeposition.Bar.SampleMeas

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Upright.Matching

open Graphical Shells
open Exchange (System)

lemma quarter_unbot (x : WithBot ℝ) : (quarter x).unbotD 0 = x.unbotD 0 / 4 := by
  cases x <;> simp [quarter]

lemma quarter_add (a : ℝ) (x : WithBot ℝ) :
    quarter (((4*a : ℝ) : WithBot ℝ) + x) = (a : WithBot ℝ) + quarter x := by
  cases x with
  | bot => simp [quarter]
  | coe r =>
    simp only [quarter, ← WithBot.coe_add, WithBot.map_coe]
    congr 1
    ring

lemma quarter_mono : Monotone quarter :=
  WithBot.monotone_map_iff.mpr fun _ _ h => by linarith

lemma quarter_sup {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    quarter (s.sup f) = s.sup fun i => quarter (f i) :=
  Finset.apply_sup_eq_sup_comp quarter quarter_mono.map_sup rfl

lemma best_left (s : System) : Windows.best s true =
    (Bar.mABot s.counts Bar.edgeMarks s.hor.toNNReal (uprightOffers s.list)).unbotD 0 / 4 := by
  rw [← quarter_unbot, Bar.mABot, quarter_sup]
  simp only [uprightOffers, quarter_add]
  rfl

lemma best_right (s : System) : Windows.best s false =
    (Bar.mJBot s.counts Bar.edgeMarks s.hor.toNNReal (uprightOffers s.list)).unbotD 0 / 4 := by
  rw [← quarter_unbot]
  rfl

lemma best_model {E : Type*} [MeasurableSpace E] {s : E → System} {H : ℝ}
    {l : Ordered.Offers} (hn : Measurable fun x => (s x).counts)
    (hg : MeasurableSet {x | good (s x).counts}) (hH : ∀ x, (s x).hor = H)
    (hl : ∀ x, (s x).list = l) :
    ∃ b : Bool → E → ℝ, (∀ J, Measurable (b J)) ∧
      ∀ x, good (s x).counts → ∀ J, Windows.best (s x) J = b J x := by
  obtain ⟨⟨a⟩,⟨c⟩⟩ := (Bar.scoresMeas E (fun x => (s x).counts) (fun _ => Bar.edgeMarks) _
    hn measurable_const hg fun _ h => h).2 H.toNNReal (uprightOffers l)
  refine ⟨fun J x => (if J then a.valR x else c.valR x) / 4, fun J => ?_, fun x hx J => ?_⟩
  · cases J
    · exact c.val_meas.div_const 4
    · exact a.val_meas.div_const 4
  · cases J
    · rw [best_right, hH, hl, c.val_eq x hx]; rfl
    · rw [best_left, hH, hl, a.val_eq x hx]; rfl

end TetrominoDeposition.Sh.Upright.Matching
