/- Measurable `boxInput` test families for sticky score deviations and start-reach (depth) events.
Generalizes `LocalBox` to any finite family of score tests paired with covering depth tests on the
same windows and sites. The depth part makes the box flow equal the true `X.score` outside the
depth failure, so membership on the box test union is, almost surely, the exact disjunction of true
score and depth failures. Adapted from `Mix/LocalMotion` (`LocalBox`, `BoxTest`, `Sample`). -/

module

public import TetrominoDeposition.Mix.PlainSpace.Level
public import TetrominoDeposition.Mix.LocalMotion.BoxTest
public import TetrominoDeposition.Mix.Bridge
public import TetrominoDeposition.Mix.SlopeRange.BoxRestrict

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open Cell (exactDepth search_event)

universe v

/-- Start and duration of a sticky window, for a score-deviation test. -/
structure ScoreSpec where
  a : Time
  r : Time
  u : ℝ
  y : ℤ
  c : ℝ
  ε : ℝ

/-- Start, duration, output site and reach threshold for a depth test. -/
structure DepthSpec where
  a : Time
  r : Time
  y : ℤ
  L : ℝ

/-- Integer depth bound matching reach threshold `L` (for `L ≥ 0`). -/
def reachD (L : ℝ) : ℕ := ⌊L⌋₊ + 1

lemma reach_lt_iff {L : ℝ} (hL : 0 ≤ L) (y x : ℤ) :
    L < |(x : ℝ) - y| ↔ ((reachD L : ℕ) : ℤ) ≤ |x - y| := by
  have e : |(x : ℝ) - y| = ((x - y).natAbs : ℕ) := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  rw [e, ← Nat.floor_lt hL, Int.abs_eq_natAbs]
  simp only [reachD]
  omega

/-- View of the outer box restricted to time window `[a, a + r]`, as counts and noise. -/
def boxView (Z : Set ℤ) (a r : Time) (g : Z → Time → ℕ × ℝ) : Counts × Noise :=
  (LocalMotion.seenCounts Z (LocalMotion.restrict (Subset.rfl : Z ⊆ Z) a (a + r) g),
   LocalMotion.seenNoise Z (LocalMotion.restrict (Subset.rfl : Z ⊆ Z) a (a + r) g))

lemma boxView_measurable (Z : Set ℤ) (a r : Time) : Measurable (boxView Z a r) :=
  ((LocalMotion.seenCounts_measurable Z).comp
    (LocalMotion.restrict_measurable Subset.rfl a (a + r))).prodMk
  ((LocalMotion.seenNoise_measurable Z).comp
    (LocalMotion.restrict_measurable Subset.rfl a (a + r)))

lemma boxView_box {S : Type*} {N : S → Counts} {W : S → Noise} {Z : Set ℤ}
    {Aout Bout a r : Time} {ω : S} (ha : Aout ≤ a) (har : a + r ≤ Bout)
    (hm : ∀ z, Monotone (N ω z)) :
    boxView Z a r (boxInput N W Z Aout Bout ω) =
      (LocalMotion.cutCounts Z a (a + r) (N ω), LocalMotion.cutNoise Z a (a + r) (W ω)) := by
  unfold boxView
  rw [LocalMotion.restrict_box Subset.rfl hm ha le_self_add har,
    LocalMotion.seen_counts, LocalMotion.seen_noise]

/-- Box test for one score deviation: `ε < |flow - c|`. -/
def scoreBoxSet (ρ : ℝ) (Z : Set ℤ) (s : ScoreSpec) : Set (Z → Time → ℕ × ℝ) :=
  {g | s.ε < |noiseFlow ρ ((boxView Z s.a s.r g).1, (boxView Z s.a s.r g).2, fun z => s.u * ((z : ℝ) - s.y)) s.y (s.a + s.r) - s.c|}

/-- Box test for one depth failure: flow of the raised profile grows without bound. -/
def depthBoxSet (ρ : ℝ) (Z : Set ℤ) (d : DepthSpec) : Set (Z → Time → ℕ × ℝ) :=
  {g | ∀ K : ℕ, ∃ M : ℕ, (K : ℝ) <
    noiseFlow ρ ((boxView Z d.a d.r g).1, (boxView Z d.a d.r g).2, LocalMotion.raised d.y (reachD d.L) M) d.y (d.a + d.r)}

lemma scoreBox_measurable (ρ : ℝ) (Z : Set ℤ) (s : ScoreSpec) :
    MeasurableSet (scoreBoxSet ρ Z s) := by
  have hv := boxView_measurable Z s.a s.r
  have hcomp : Measurable fun g : Z → Time → ℕ × ℝ =>
      noiseFlow ρ ((boxView Z s.a s.r g).1, (boxView Z s.a s.r g).2,
        fun z => s.u * ((z : ℝ) - s.y)) s.y (s.a + s.r) :=
    (noiseFlow_measurable ρ s.y (s.a + s.r)).comp
      (hv.fst.prodMk (hv.snd.prodMk measurable_const))
  exact measurableSet_lt measurable_const ((hcomp.sub_const s.c).norm)

lemma depthBox_measurable (ρ : ℝ) (Z : Set ℤ) (d : DepthSpec) :
    MeasurableSet (depthBoxSet ρ Z d) := by
  have hv := boxView_measurable Z d.a d.r
  have mf (M : ℕ) : Measurable fun g : Z → Time → ℕ × ℝ =>
      noiseFlow ρ ((boxView Z d.a d.r g).1, (boxView Z d.a d.r g).2,
        LocalMotion.raised d.y (reachD d.L) M) d.y (d.a + d.r) :=
    (noiseFlow_measurable ρ d.y (d.a + d.r)).comp
      (hv.fst.prodMk (hv.snd.prodMk measurable_const))
  have he : depthBoxSet ρ Z d =
      ⋂ K : ℕ, ⋃ M : ℕ, {g | (K : ℝ) < noiseFlow ρ ((boxView Z d.a d.r g).1,
        (boxView Z d.a d.r g).2, LocalMotion.raised d.y (reachD d.L) M) d.y (d.a + d.r)} := by
    ext g
    simp [depthBoxSet]
  rw [he]
  exact MeasurableSet.iInter fun K => MeasurableSet.iUnion fun M =>
    measurableSet_lt measurable_const (mf M)

/-- Family box test: union of all score tests and depth tests. -/
def familyBoxSet (ρ : ℝ) (Z : Set ℤ) (Ss : Finset ScoreSpec) (Sd : Finset DepthSpec) :
    Set (Z → Time → ℕ × ℝ) :=
  (⋃ s ∈ Ss, scoreBoxSet ρ Z s) ∪ (⋃ d ∈ Sd, depthBoxSet ρ Z d)

lemma familyBox_measurable (ρ : ℝ) (Z : Set ℤ) (Ss : Finset ScoreSpec) (Sd : Finset DepthSpec) :
    MeasurableSet (familyBoxSet ρ Z Ss Sd) := by
  refine (Finset.measurableSet_biUnion Ss fun s _ => scoreBox_measurable ρ Z s).union ?_
  exact Finset.measurableSet_biUnion Sd fun d _ => depthBox_measurable ρ Z d

/-- Clean sample on which both the physical scores and the sticky clocks behave. -/
def CleanBox {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (ω : Ω) : Prop :=
  good (X.N ω) ∧ exactDepth (X.N ω) ∧
    (∀ a t : Time, a ≤ t → ∀ x, (noiseRoutes X.d (eClocks X ω) (sNoise X ω) a t x).Finite) ∧
    good (eClocks X ω) ∧ (∀ i, IsCadlag (sNoise X ω i))

lemma cleanBox_ae {Ω : Type v} [MeasurableSpace Ω] (X : Diagram Ω) :
    ∀ᵐ ω ∂X.law, CleanBox X ω := by
  obtain ⟨hl, -⟩ := Bridge.stickyBridge Ω X
  filter_upwards [search_event X.clocks.1, search_event hl.clocks, hl.cadlag] with ω h hg hc
  obtain ⟨U, -, hU⟩ := noiseConstruction X.d
  exact ⟨h.1, h.2, (fun a t hat x => ((hU _ hg.1 _ hc 0).2.2 a t hat x).1), hg.1, hc⟩

/-- A route of the sticky noise is bounded by the score between its endpoints. -/
lemma route_le_score {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    (hn : good (X.N ω)) (a r : Time) {y : ℤ} {c : List ℤ × ℤ × ℝ}
    (hf : (noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + r) y).Finite)
    (hc : c ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + r) y) :
    ∃ q, X.HasScore a r 0 c.2.1 y ω q ∧ c.2.2 ≤ q := by
  let A := (fun b : List ℤ × ℤ × ℝ => b.2.2 + 0 * ((c.2.1 : ℝ) - y)) ''
    {b ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + r) y | b.2.1 = c.2.1}
  have hsub : {b ∈ noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + r) y | b.2.1 = c.2.1} ⊆
      noiseRoutes X.d (eClocks X ω) (sNoise X ω) a (a + r) y := fun b hb => hb.1
  have hA : A.Finite := (hf.subset hsub).image _
  have hm : c.2.2 + 0 * ((c.2.1 : ℝ) - y) ∈ A := ⟨c, ⟨hc, rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := hA.exists_maximal ⟨_, hm⟩
  have hg : IsGreatest A q := ⟨hq.1, fun b hb => (le_total b q).elim id fun h => hq.2 hb h⟩
  refine ⟨q, (Bridge.score_sites X hn a r c.2.1 y 0 q).mpr hg, ?_⟩
  simpa using hg.2 hm

/-- On a clean sample, a window's `Far` predicate is the true reach event, and away from it
the box flow of a line equals the true `X.score`. -/
lemma window_flow_facts {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    {Z : Set ℤ} {a r : Time} {y : ℤ} {D : ℕ} {L : ℝ}
    (hat : a ≤ a + r) (hL : 0 ≤ L) (hD : D = reachD L)
    (hZ : ∀ z : ℤ, |z - y| ≤ (D : ℤ) → z ∈ Z)
    (hc : CleanBox X ω) :
    (LocalMotion.Far X.d (LocalMotion.cutCounts Z a (a + r) (eClocks X ω))
        (LocalMotion.cutNoise Z a (a + r) (sNoise X ω)) a (a + r) y D ↔
      ∃ x q, X.HasScore a r 0 x y ω q ∧ L < |(x : ℝ) - y|) ∧
    (¬ LocalMotion.Far X.d (LocalMotion.cutCounts Z a (a + r) (eClocks X ω))
        (LocalMotion.cutNoise Z a (a + r) (sNoise X ω)) a (a + r) y D →
      ∀ u : ℝ, noiseFlow X.d (LocalMotion.cutCounts Z a (a + r) (eClocks X ω),
        LocalMotion.cutNoise Z a (a + r) (sNoise X ω), fun z => u * ((z : ℝ) - y)) y (a + r) =
          X.score a r u y ω) := by
  obtain ⟨hnX, hdX, hfin, hn, hw⟩ := hc
  have hm := LocalMotion.cut_regular hat hn.1 (Z := Z)
  have hu := LocalMotion.cutNoise_cadlag (Z := Z) hat hw
  have hA := LocalMotion.cut_agree (Z := Z) hat hn.1 (sNoise X ω) (o := y) (D := D) hZ
  have big (x : ℤ) : L < |(x : ℝ) - y| ↔ (D : ℤ) ≤ |x - y| := by
    rw [hD]
    exact reach_lt_iff hL y x
  have hfar : LocalMotion.Far X.d (eClocks X ω) (sNoise X ω) a (a + r) y D ↔
      ∃ x q, X.HasScore a r 0 x y ω q ∧ L < |(x : ℝ) - y| := by
    constructor
    · rintro ⟨p, hp, hz⟩
      have hfin' := hfin a (a + r) hat y
      obtain ⟨q, hq, -⟩ := route_le_score hnX a r hfin' hp
      exact ⟨p.2.1, q, hq, (big _).mpr hz⟩
    · rintro ⟨x, q, hq, hz⟩
      obtain ⟨c, ⟨hc, hx⟩, -⟩ := ((Bridge.score_sites X hnX a r x y 0 q).mp hq).1
      exact ⟨c, hc, by rw [hx]; exact (big x).mp hz⟩
  have ff := LocalMotion.far_iff (ρ := X.d) hA hn.1 hm hw hu hat
  have hflow := LocalMotion.far_flow (ρ := X.d) (Z := Z) hat hn hw y D
  constructor
  · exact ff.symm.trans hfar
  · intro hfarbox
    have hf : ¬ LocalMotion.Far X.d (eClocks X ω) (sNoise X ω) a (a + r) y D :=
      fun hfe => hfarbox (ff.mp hfe)
    have hr := LocalMotion.routes_eq hA hn.1 hm hw hu hat hf
    intro u
    have h1 := LocalMotion.box_flow (ρ := X.d) (Z := Z) hat hn hw (fun z => u * ((z : ℝ) - y)) y
    have h2 := Bridge.score_line X hnX hdX a r y u
    rw [hr] at h2
    refine h1.unique ?_
    simpa only [add_comm] using h2

/-- Membership in the box depth test is, almost surely, the true reach event. -/
lemma depthBox_mem_iff {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout : Time} {d : DepthSpec}
    (hρ : X.d = ρ) (ha : Aout ≤ d.a) (hb : d.a + d.r ≤ Bout) (hL : 0 ≤ d.L)
    (hZ : ∀ z : ℤ, |z - d.y| ≤ ((reachD d.L : ℕ) : ℤ) → z ∈ Z)
    (hc : CleanBox X ω) :
    boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈ depthBoxSet ρ Z d ↔
      ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y| := by
  have hat : d.a ≤ d.a + d.r := le_self_add
  have hm : ∀ z, Monotone (eClocks X ω z) := fun z => (hc.2.2.2.1.1 z).2.1
  obtain ⟨hfar, -⟩ := window_flow_facts (Z := Z) (a := d.a) (r := d.r) (y := d.y)
    (D := reachD d.L) (L := d.L) hat hL rfl hZ hc
  have hvs := boxView_box (Z := Z) (N := eClocks X) (W := sNoise X) (ω := ω) ha hb hm
  have hflow := LocalMotion.far_flow (ρ := X.d) (Z := Z) (n := eClocks X ω) (w := sNoise X ω)
    (a := d.a) (t := d.a + d.r) hat hc.2.2.2.1 hc.2.2.2.2 d.y (reachD d.L)
  change (∀ K : ℕ, ∃ M : ℕ, (K : ℝ) <
    noiseFlow ρ ((boxView Z d.a d.r (boxInput (eClocks X) (sNoise X) Z Aout Bout ω)).1,
      (boxView Z d.a d.r (boxInput (eClocks X) (sNoise X) Z Aout Bout ω)).2,
      LocalMotion.raised d.y (reachD d.L) M) d.y (d.a + d.r)) ↔ _
  rw [hvs, ← hρ]
  exact hflow.trans hfar

/-- When the paired depth test does not fire, the box score test is the true score test. -/
lemma scoreBox_mem_of_not_far {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout : Time} {s : ScoreSpec} {L : ℝ}
    (hρ : X.d = ρ) (ha : Aout ≤ s.a) (hb : s.a + s.r ≤ Bout) (hL : 0 ≤ L)
    (hZ : ∀ z : ℤ, |z - s.y| ≤ ((reachD L : ℕ) : ℤ) → z ∈ Z)
    (hnf : ¬ (∃ x q, X.HasScore (↑s.a) (↑s.r) 0 x s.y ω q ∧ L < |(x : ℝ) - s.y|))
    (hc : CleanBox X ω) :
    (boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈ scoreBoxSet ρ Z s) ↔
      s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c| := by
  have hat : s.a ≤ s.a + s.r := le_self_add
  have hm : ∀ z, Monotone (eClocks X ω z) := fun z => (hc.2.2.2.1.1 z).2.1
  obtain ⟨hfar, hflow⟩ := window_flow_facts (Z := Z) (a := s.a) (r := s.r) (y := s.y)
    (D := reachD L) (L := L) hat hL rfl hZ hc
  have hvs := boxView_box (Z := Z) (N := eClocks X) (W := sNoise X) (ω := ω) ha hb hm
  have hfe : ¬ LocalMotion.Far X.d (LocalMotion.cutCounts Z s.a (s.a + s.r) (eClocks X ω))
      (LocalMotion.cutNoise Z s.a (s.a + s.r) (sNoise X ω)) s.a (s.a + s.r) s.y (reachD L) :=
    fun h => hnf (hfar.mp h)
  have hv := hflow hfe s.u
  change (s.ε < |noiseFlow ρ
    ((boxView Z s.a s.r (boxInput (eClocks X) (sNoise X) Z Aout Bout ω)).1,
      (boxView Z s.a s.r (boxInput (eClocks X) (sNoise X) Z Aout Bout ω)).2,
      fun z => s.u * ((z : ℝ) - s.y)) s.y (s.a + s.r) - s.c|) ↔ _
  rw [hvs, ← hρ, hv]

/-- **Box family a.e. equivalence.** For any finite score family `Ss` and depth family `Sd`
whose windows lie in the outer box, whose depth neighborhoods lie in `Z`, and such that
every score test has a depth test on the same window and output site, membership in the
measurable box set is, almost surely, the disjunction of the true score and depth failures. -/
theorem familyBox_iff {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {Z : Set ℤ} {Aout Bout : Time} {Ss : Finset ScoreSpec} {Sd : Finset DepthSpec}
    (hρ : X.d = ρ)
    (hsa : ∀ s ∈ Ss, Aout ≤ s.a) (hsb : ∀ s ∈ Ss, s.a + s.r ≤ Bout)
    (hda : ∀ d ∈ Sd, Aout ≤ d.a) (hdb : ∀ d ∈ Sd, d.a + d.r ≤ Bout)
    (hdL : ∀ d ∈ Sd, 0 ≤ d.L)
    (hdZ : ∀ d ∈ Sd, ∀ z : ℤ, |z - d.y| ≤ ((reachD d.L : ℕ) : ℤ) → z ∈ Z)
    (hcov : ∀ s ∈ Ss, ∃ d ∈ Sd, d.a = s.a ∧ d.r = s.r ∧ d.y = s.y) :
    ∀ᵐ ω ∂X.law, boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈ familyBoxSet ρ Z Ss Sd ↔
      ω ∈ (⋃ s ∈ Ss, {ω | s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c|}) ∪
        (⋃ d ∈ Sd, {ω | ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|}) := by
  filter_upwards [cleanBox_ae X] with ω hc
  have hDmem : ∀ d ∈ Sd, (boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈ depthBoxSet ρ Z d) ↔
      (∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|) :=
    fun d hd => depthBox_mem_iff hρ (hda d hd) (hdb d hd) (hdL d hd) (hdZ d hd) hc
  -- For each score test, find a covering depth item and its reach equality.
  have hSdir : ∀ s ∈ Ss, (boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈ scoreBoxSet ρ Z s) →
      (s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c|) ∨
      (∃ d ∈ Sd, ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|) := by
    intro s hs hin
    obtain ⟨d, hd, e1, e2, e3⟩ := hcov s hs
    by_cases hQ : ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|
    · exact Or.inr ⟨d, hd, hQ⟩
    · left
      have hnf : ¬ (∃ x q, X.HasScore (↑s.a) (↑s.r) 0 x s.y ω q ∧ d.L < |(x : ℝ) - s.y|) := by
        rw [← e1, ← e2, ← e3]
        exact hQ
      have hZ' : ∀ z : ℤ, |z - s.y| ≤ ((reachD d.L : ℕ) : ℤ) → z ∈ Z := by
        rw [← e3]
        exact hdZ d hd
      exact (scoreBox_mem_of_not_far hρ (hsa s hs) (hsb s hs) (hdL d hd) hZ' hnf hc).mp hin
  have hSback : ∀ s ∈ Ss, (s.ε < |X.score (↑s.a) (↑s.r) s.u s.y ω - s.c|) →
      (boxInput (eClocks X) (sNoise X) Z Aout Bout ω ∈ scoreBoxSet ρ Z s) ∨
      (∃ d ∈ Sd, ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|) := by
    intro s hs hin
    obtain ⟨d, hd, e1, e2, e3⟩ := hcov s hs
    by_cases hQ : ∃ x q, X.HasScore (↑d.a) (↑d.r) 0 x d.y ω q ∧ d.L < |(x : ℝ) - d.y|
    · exact Or.inr ⟨d, hd, hQ⟩
    · left
      have hnf : ¬ (∃ x q, X.HasScore (↑s.a) (↑s.r) 0 x s.y ω q ∧ d.L < |(x : ℝ) - s.y|) := by
        rw [← e1, ← e2, ← e3]
        exact hQ
      have hZ' : ∀ z : ℤ, |z - s.y| ≤ ((reachD d.L : ℕ) : ℤ) → z ∈ Z := by
        rw [← e3]
        exact hdZ d hd
      exact (scoreBox_mem_of_not_far hρ (hsa s hs) (hsb s hs) (hdL d hd) hZ' hnf hc).mpr hin
  simp only [familyBoxSet, mem_union, mem_iUnion, mem_ofPred_eq, ]
  constructor
  · rintro (⟨s, hs, hin⟩ | ⟨d, hd, hin⟩)
    · rcases hSdir s hs hin with h | ⟨d, hd, hQ⟩
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr ⟨d, hd, hQ⟩
    · exact Or.inr ⟨d, hd, (hDmem d hd).mp hin⟩
  · rintro (⟨s, hs, hP⟩ | ⟨d, hd, hQ⟩)
    · rcases hSback s hs hP with h | ⟨d', hd', hQ'⟩
      · exact Or.inl ⟨s, hs, h⟩
      · exact Or.inr ⟨d', hd', (hDmem d' hd').mpr hQ'⟩
    · exact Or.inr ⟨d, hd, (hDmem d hd).mpr hQ⟩

end TetrominoDeposition.Mix.SlopeRange
