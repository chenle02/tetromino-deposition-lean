/-
Le Chen. L:mix-count-meetings: the joins from and to two sites over a
band of three equal parts, as an event of the band only. The event moves with the launches, so
its probability is that of the band which ends at time zero. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.FreeScores.Reduce
public import TetrominoDeposition.Mix.Interior.Setting
public import TetrominoDeposition.Mix.Interior.Shift
import TetrominoDeposition.Mix.Interior.Slide
import TetrominoDeposition.Mix.Shell.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.FreeScores

open Cell (AxisZ)
open Shells Shells.PanelShift

/-- All sites of I at the times b + t + l with l in V are joined to x from the time b on, and all
sites of J at these times are joined to y before the time b + 3t, each at a cost of at most K. -/
def Spokes (v K t : ℝ) (V : Set ℝ) (x y : ℤ) (I J : Set ℤ) (b : ℝ) (Y : AxisZ) : Prop :=
  (∀ l ∈ V, ∀ u ∈ I, ∃ p,
    Endpoints Y none (Shells.before b) (Shells.before (b+t+l)) x u p ∧ p.cost v ≤ K) ∧
  ∀ l ∈ V, ∀ u ∈ J, ∃ p,
    Endpoints Y none (Shells.after (b+t+l)) (Shells.before (b+3*t)) u y p ∧ p.cost v ≤ K

lemma time_le {a c : Layer} (h : a ≤ c) : time a ≤ time c := by
  rcases Prod.Lex.le_iff.1 h with h | h
  exacts [h.le,h.1.le]

variable {v K t : ℝ} {V : Set ℝ} {x y : ℤ} {I J : Set ℤ} {b r : ℝ} {Y Z : AxisZ}

lemma move_join (h : Interior.Follows b (3*t) r Y Z) {a c : Layer} {i j : ℤ}
    (ha : b ≤ time a) (hc : time c ≤ b+3*t)
    (hp : ∃ p, Endpoints Y none a c i j p ∧ p.cost v ≤ K) :
    ∃ p, Endpoints Z none (slide r a) (slide r c) i j p ∧ p.cost v ≤ K := by
  obtain ⟨p,hp,hk⟩ := hp
  refine ⟨carry r p,Shell.carry_endpoints (fun u z h1 h2 => h u ⟨?_,?_⟩ z) hp,?_⟩
  · exact ha.trans (time_le h1)
  · exact (time_le h2).trans hc
  · rwa [Interior.carry_cost]

lemma spokes_move (ht : 0 ≤ t) (hV : V ⊆ Icc 0 t) (h : Interior.Follows b (3*t) r Y Z)
    (hY : Spokes v K t V x y I J b Y) : Spokes v K t V x y I J (b+r) Z := by
  constructor
  · intro l hl u hu
    have hm := hV hl
    have := move_join h (a := Shells.before b) (c := Shells.before (b+t+l)) le_rfl
      (show b+t+l ≤ b+3*t by linarith [hm.2]) (hY.1 l hl u hu)
    rwa [slide_before,slide_before,show b+t+l+r = b+r+t+l by ring] at this
  · intro l hl u hu
    have hm := hV hl
    have := move_join h (a := Shells.after (b+t+l)) (c := Shells.before (b+3*t))
      (show b ≤ b+t+l by linarith [hm.1]) le_rfl (hY.2 l hl u hu)
    rwa [slide_after,slide_before,show b+t+l+r = b+r+t+l by ring,
      show b+3*t+r = b+r+3*t by ring] at this

lemma spokes_iff (ht : 0 ≤ t) (hV : V ⊆ Icc 0 t) (h : Interior.Follows b (3*t) r Y Z) :
    Spokes v K t V x y I J b Y ↔ Spokes v K t V x y I J (b+r) Z := by
  refine ⟨spokes_move ht hV h,fun hZ => ?_⟩
  have := spokes_move ht hV h.back hZ
  rwa [add_neg_cancel_right] at this

open Diameter (Visible)

private lemma join_read (v K : ℝ) (a c : Layer) (i j : ℤ) :
    Visible id (fun X => ∃ p, Endpoints X none a c i j p ∧ p.cost v ≤ K) := by
  have h : Visible id (fun X => ∃ p : History, p.Across X none a c ∧ p.start = i ∧
      p.finish = j ∧ v * (time c - time a) - p.reward ≤ K) := by
    refine Visible.path measurable_id fun p hp =>
      (Visible.of_meas (measurableSet_eq_fun hp.start measurable_const)).and
        ((Visible.of_meas (measurableSet_eq_fun hp.finish measurable_const)).and ?_)
    exact Visible.of_meas (measurableSet_le (measurable_const.sub hp.reward) measurable_const)
  refine h.congr fun X _ => ⟨?_,?_⟩
  · rintro ⟨p,hp,hi,hj,hs⟩
    exact ⟨p,⟨hp,hi,hj⟩,by rwa [History.cost,History.duration,hp.2.2,hp.2.1]⟩
  · rintro ⟨p,⟨hp,hi,hj⟩,hs⟩
    exact ⟨p,hp,hi,hj,by rwa [History.cost,History.duration,hp.2.2,hp.2.1] at hs⟩

private lemma all_read {ι : Type} {U : Set ι} (hU : U.Countable) {E : ι → AxisZ → Prop}
    (h : ∀ i, Visible id (E i)) : Visible id (fun X => ∀ i ∈ U, E i X) := by
  have := hU.to_subtype
  have he : Visible id (fun X => ∀ i : U, E i X) := Visible.all (fun i => h i.val)
  exact he.congr fun _ _ => by simp only [Subtype.forall]

/-- With countably many times the event has a measurable test. -/
lemma spokes_read (hV : V.Countable) (v K t : ℝ) (x y : ℤ) (I J : Set ℤ) (b : ℝ) :
    ∃ E, Reads (Spokes v K t V x y I J b) E := by
  change Visible id (Spokes v K t V x y I J b)
  unfold Spokes
  exact (all_read hV fun l => all_read (Set.to_countable _) fun u => join_read _ _ _ _ _ _).and
    (all_read hV fun l => all_read (Set.to_countable _) fun u => join_read _ _ _ _ _ _)

/-- The probability of the joins does not depend on the place of the band. -/
lemma spokes_shift {S : Type*} [MeasurableSpace S] (X : Ages.Diagram S) (ht : 0 ≤ t)
    (hV : V ⊆ Icc 0 t) (hc : V.Countable) (b : ℝ) :
    (X.law.prod X.law).real {ω | Spokes v K t V x y I J b (film X ω)} =
      (X.law.prod X.law).real {ω | Spokes v K t V x y I J (-(3*t)) (film X ω)} := by
  obtain ⟨D⟩ := Interior.film_data X
  exact Interior.event_shift D (t := 3*t) (Spokes v K t V x y I J)
    (fun _ _ _ _ h => spokes_iff ht hV h) b (spokes_read hc ..)

end TetrominoDeposition.Mix.FreeScores
