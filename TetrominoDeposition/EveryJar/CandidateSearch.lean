/-
Le Chen. T:line-variance (c), proof: one search among the candidates bounds the paths of
every masked history. Book, Chapter 13 (S:jar-more, L:jar-law, Step 3).
-/
module

public import TetrominoDeposition.EveryJar.CandidateTarget
public import TetrominoDeposition.Cell.ProposalClosure
public import TetrominoDeposition.Cell.DepthClosure
public import TetrominoDeposition.Cell.GridHits
public import TetrominoDeposition.Cell.Edge.RowCut

@[expose] public section
noncomputable section

set_option autoImplicit false

universe v

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.EveryJar

open Graphical Cell Cell.Retention

variable {n : Counts} {J C : Finset ℤ} {s t : Time}

lemma halve_time (u : Time) : 2 * (u / 2) = u := mul_div_cancel₀ u two_ne_zero

/-- The backward search among the candidates is the search of the clocks at doubled times. -/
lemma series_candidates (hn : regular n) (k : ℕ) : ∀ (x : ℤ) (w d : Set Time),
    (∀ u, u ∈ w ↔ 2 * u ∈ d) →
      (series (candidates n) s J C k x w ↔ series n (2 * s) J C k x d) := by
  induction k with
  | zero => exact fun _ _ _ _ => Iff.rfl
  | succ k ih =>
    intro x w d hw
    have hI (u v : Time) : v ∈ Ioo s u ↔ 2 * v ∈ Ioo (2 * s) (2 * u) :=
      (and_congr double_strict.lt_iff_lt double_strict.lt_iff_lt).symm
    constructor
    · rintro ⟨u, hu, j, hj, hr, c, hc, h⟩
      exact ⟨2 * u, (hw u).1 hu, j, hj, (candidates_ring hn).1 hr, c, hc,
        (ih _ _ _ (hI u)).1 h⟩
    · rintro ⟨u, hu, j, hj, hr, c, hc, h⟩
      rw [← halve_time u] at hu hr h
      exact ⟨u / 2, (hw _).2 hu, j, hj, (candidates_ring hn).2 hr, c, hc,
        (ih _ _ _ (hI _)).2 h⟩

lemma ahead_candidates (hn : regular n) (k : ℕ) : ∀ (x : ℤ) (s : Time),
    (ahead (candidates n) t J C k x s ↔ ahead n (2 * t) J C k x (2 * s)) := by
  induction k with
  | zero => exact fun _ _ => Iff.rfl
  | succ k ih =>
    intro x s
    have hI (u : Time) : u ∈ Ioc s t ↔ 2 * u ∈ Ioc (2 * s) (2 * t) :=
      (and_congr double_strict.lt_iff_lt double_strict.le_iff_le).symm
    constructor
    · rintro ⟨u, hu, c, hc, hr, j, hj, h⟩
      exact ⟨2 * u, (hI u).1 hu, c, hc, (candidates_ring hn).1 hr, j, hj, (ih _ _).1 h⟩
    · rintro ⟨u, hu, c, hc, hr, j, hj, h⟩
      rw [← halve_time u] at hu hr h
      exact ⟨u / 2, (hI _).2 hu, c, hc, (candidates_ring hn).2 hr, j, hj, (ih _ _).2 h⟩

lemma seek_candidates (hn : regular n) (side : EndFixed) (z : ℤ) (k : ℕ) :
    seek side (candidates n) J C s t z k ↔ seek side n J C (2 * s) (2 * t) z k := by
  cases side with
  | output => exact series_candidates hn k z _ _ fun u =>
      (and_congr double_strict.lt_iff_lt double_strict.le_iff_le).symm
  | input => exact ahead_candidates hn k z s

lemma seek_portion (hn : good n) (K : Bits) (e : Bool) (side : EndFixed) (z : ℤ) (k : ℕ)
    (h : seek side (portion e n K) J C s t z k) : seek side (candidates n) J C s t z k :=
  Edge.seek_mono (fun _ _ hr => ((stream_ring (candidates_good hn).1 K e).1 hr).1) h

/-- An earlier start gives a larger backward search. -/
lemma series_earlier {r : Time} (hr : s ≤ r) (k : ℕ) : ∀ (x : ℤ) (w : Set Time),
    series n r J C k x w → series n s J C k x w := by
  induction k with
  | zero => exact fun _ _ _ => trivial
  | succ k ih =>
    rintro x w ⟨u, hu, j, hj, hr', c, hc, h⟩
    exact ⟨u, hu, j, hj, hr', c, hc, series_mono (ih _ _ h) fun _ hv => ⟨hr.trans_lt hv.1, hv.2⟩⟩

/-- A path in a smaller window is found by the search of the larger one. -/
lemma route_seek {b : Marks} {r v : Time} (hr : s ≤ r) (hv : v ≤ t) {w : Set Time}
    (hw : w ⊆ Ioc r v) {x y q : ℤ} {cs : List ℤ} (h : Route n b r y w cs x q) (side : EndFixed) :
    seek side n outputs inputs s t (side.pin x y) cs.length := by
  cases side with
  | output =>
    exact series_mono (series_earlier hr _ _ _ (route_back (all_fit b) h))
      fun _ hu => ⟨hr.trans_lt (hw hu).1, (hw hu).2.trans hv⟩
  | input =>
    exact ahead_widen (route_ahead (k := 0) (all_fit b) h hw fun _ _ => trivial) hr hv

theorem jarSearches : JarSearches.{v} := by
  refine ⟨fun n hn K e side J C s t z k => seek_portion hn K e side z k, ?_⟩
  intro Ω _ P _ N h
  have hg := (depth_and_good h).2
  constructor
  · intro side J C s t hst z
    refine depth_law (fun ω => by cases side <;> trivial) fun k => ?_
    have he : {ω | seek side (candidates (N ω)) J C s t z k} =ᵐ[P]
        {ω | seek side (N ω) J C (2 * s) (2 * t) z k} := by
      filter_upwards [hg] with ω hn
      exact seek_candidates hn.1 side z k
    obtain ⟨hm, hb⟩ := seek_bound h side (double_strict.monotone hst) J C z k
    refine ⟨hm.congr he.symm, (measureReal_congr he).trans_le (hb.trans_eq ?_)⟩
    push_cast
    ring
  · filter_upwards [hg, all_searches h] with ω hn hf
    have hx : exactDepth (candidates (N ω)) := exactDepth_of_finite fun side J C s t hst z => by
      obtain ⟨k, hk⟩ := hf side J C (2 * s) (2 * t) (double_strict.monotone hst) z
      exact ⟨k, fun h => hk ((seek_candidates hn.1 side z _).1 h)⟩
    intro side s t hst z D K e b r v hr hv w hw x y cs q hz hR
    have hs := route_seek hr hv hw hR side
    rw [hz] at hs
    have hD : cs.length ≤ D := (hx side outputs inputs s t hst z _).1
      (seek_portion hn K e side z _ hs)
    obtain ⟨h₁, h₂⟩ := route_size hR
    have hc : (cs.length : ℤ) ≤ D := by exact_mod_cast hD
    exact ⟨hD, by omega, by omega⟩

end TetrominoDeposition.EveryJar
