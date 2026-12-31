/-
Le Chen. Proof of L:mix-a35, third part: the price of a short interval.
By the redraw bound every route of the marked clocks over a sticky time of at most 2R costs at
most 82 R, for all starting sites in a finite set and all pairs of ages in the interval at
once. The constants are absolute: the drift of the fraction cancels in the centred score.
Book, Chapter 19 and L:mix-redraw.
-/
module

public import TetrominoDeposition.Mix.Joins.PairRoute
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Mix.RedrawClosure
import TetrominoDeposition.Mix.ScoreSticky
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell
open Ages (Diagram)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- Every route from a site of Y between two ages of [A,B] ends within 30 R of its start and has a
centred score of at least -20 R. -/
def Priced (A B : Time) (Y : Finset ℤ) (R : ℝ) (ω : S) : Prop :=
  ∀ x ∈ Y, ∀ a t : Time, A ≤ a → a ≤ t → t ≤ B → ∀ (cs : List ℤ) (y q : ℤ),
    Route (X.N ω) (marks (X.B ω)) (X.physical a) x (Ioc (X.physical a) (X.physical t)) cs y q →
      |(y : ℝ) - x| ≤ 30 * R ∧ -(20 * R) ≤ X.d * q - X.drift * ((t : ℝ) - a)

/-- A route without the reward for stays, on the same steps, has no larger score. -/
lemma route_unpaid {d q : ℝ} {n : Counts} {w : Noise} {a t : Time} {e : Bool} {x y : ℤ}
    {c : List ℤ} (hd : 0 ≤ d) (h : NoiseRoute d n w a e t x c y q) :
    ∃ q', NoiseRoute 0 n w a e t x c y q' ∧ q' ≤ q := by
  induction h with
  | stop no => exact ⟨_, .stop no, le_rfl⟩
  | step hu hit last hc tail ih =>
    obtain ⟨q', h1, h2⟩ := ih
    refine ⟨_, .step hu hit last hc h1, ?_⟩
    split_ifs <;> linarith

/-- The redraw bound on the marked clocks. -/
theorem priced_prob {A B : Time} (Y : Finset ℤ) {R : ℝ} (hR : 1 ≤ R) (hAB : A ≤ B)
    (hB : (B : ℝ) - A ≤ 2 * R) :
    X.law.real {ω | ¬ Priced X A B Y R ω} ≤ 3 * Y.card * exp (-3 * R) := by
  refine le_trans ?_ (redrawBound S X.law (eClocks X) (sNoise X)
    (Bridge.noise_law X).toStickyNoise R A B Y hR hAB hB)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event X.clocks.1] with ω hω bad ok
  refine bad fun x hx a t hAa hat htB cs y q hr => ?_
  obtain ⟨p, rfl⟩ := exists_add_of_le hat
  rw [Bridge.clock_eq, Bridge.clock_eq] at hr
  obtain ⟨c, hc⟩ := (Bridge.ends_iff X hω.1.1 a p y x _).2 ⟨q, ⟨cs, hr⟩, rfl⟩
  obtain ⟨q', k, h1⟩ := route_unpaid (Bridge.d_pos X).le hc
  obtain ⟨-, h2, h3⟩ := ok x hx (a + p) ⟨hAa.trans hat, htB⟩ a ⟨hAa, hat⟩ true c y q' k
  refine ⟨h2, ?_⟩
  rw [NNReal.coe_add, add_sub_cancel_left]
  exact (abs_le.1 h3).1.trans h1

/-- On that event each such route costs at most 82 R. -/
lemma Priced.cost {A B a t : Time} {Y : Finset ℤ} {R : ℝ} {ω : S} (h : Priced X A B Y R ω)
    (hR : 0 ≤ R) (hB : (B : ℝ) - A ≤ 2 * R) {x : ℤ} (hx : x ∈ Y) (hA : A ≤ a) (hat : a ≤ t)
    (ht : t ≤ B) {cs : List ℤ} {y q : ℤ}
    (hr : Route (X.N ω) (marks (X.B ω)) (X.physical a) x
      (Ioc (X.physical a) (X.physical t)) cs y q) :
    ((t : ℝ) - a) * X.speed 0 - (X.d * q - X.drift * ((t : ℝ) - a)) ≤ 82 * R := by
  have h1 := (h x hx a t hA hat ht cs y q hr).2
  obtain ⟨-, -, h0, h3⟩ := sticky_speed X
  have h2 := (abs_nonneg _).trans (h0 0).2
  have h4 : (A : ℝ) ≤ a := NNReal.coe_le_coe.2 hA
  have h5 : (t : ℝ) ≤ B := NNReal.coe_le_coe.2 ht
  have h6 : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 hat
  have h7 : ((t : ℝ) - a) * X.speed 0 ≤ (2 * R) * 31 :=
    mul_le_mul (by linarith) (h3.trans (by linarith [Real.exp_one_lt_d9])) h2 (by linarith)
  linarith

end TetrominoDeposition.Mix.Joins
