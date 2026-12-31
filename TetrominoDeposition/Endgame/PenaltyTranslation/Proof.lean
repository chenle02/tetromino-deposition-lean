/-
Le Chen. Proof of PenaltyTranslation: the terminal penalty at the horizon s ≤ 2t is the
interval penalty at the horizon 2t, translated by 2t − s. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Endgame.PenaltyTranslation.Target
public import TetrominoDeposition.Cell.Probe
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

namespace Translation

open Graphical Cell

/-- A route keeps its steps when the lower cut is raised below its first
step time. The stop condition only weakens. -/
lemma route_later {n : Counts} {b : Marks} {r : Time} {x : ℤ} {w : Set Time} {cs : List ℤ}
    {y q : ℤ} (h : Route n b r x w cs y q) (hw : w ⊆ Ioi r) :
    ∃ ε : Time, 0 < ε ∧ ∀ r' : Time, r < r' → r' < r + ε →
      Route n b r' x (w ∩ Ioi r') cs y q := by
  induction h with
  | stop none =>
    exact ⟨1, one_pos, fun r' _ _ => Route.stop fun u hu => none u hu.1⟩
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
    obtain ⟨ε, hε, H⟩ := ih (fun v hv => hv.1)
    have hur : r < u := hw hu
    refine ⟨min ε (u - r), lt_min hε (tsub_pos_of_lt hur), fun r' h1 h2 => ?_⟩
    have hr'u : r' < u := by
      have := h2.trans_le (add_le_add_right (min_le_right _ _) r)
      rwa [add_tsub_cancel_of_le hur.le] at this
    have e : Ioo r u ∩ Ioi r' = Ioo r' u := by
      ext v
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩
        exact ⟨h', h⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨h1.trans h, h'⟩, h⟩
    have ht := H r' h1 (h2.trans_le (add_le_add_right (min_le_left _ _) r))
    rw [e] at ht
    exact Route.step ⟨hu, hr'u⟩ fire hit (fun v hv hc => last v hv.1 hc) read ht

/-- The countable family of cuts below s: nonnegative rationals and s itself. -/
def cuts (s : Time) : Set Time := insert s (range fun q : ℚ => (q : ℝ).toNNReal)

lemma cuts_countable (s : Time) : (cuts s).Countable :=
  (countable_range _).insert s

lemma exists_cut {r s ε : Time} (hr : r < s) (hε : 0 < ε) :
    ∃ r' ∈ cuts s, r < r' ∧ r' < r + ε ∧ r' ≤ s := by
  have hm : (r : ℝ) < min ((r : ℝ) + ε) s := lt_min (by simp [hε]) (by exact_mod_cast hr)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hm
  have hq0 : (0 : ℝ) ≤ q := r.2.trans hq1.le
  refine ⟨(q : ℝ).toNNReal, Or.inr ⟨q, rfl⟩, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]
    exact hq1
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0, NNReal.coe_add]
    exact hq2.trans_le (min_le_left _ _)
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
    exact (hq2.trans_le (min_le_right _ _)).le

/-- One cut r of the terminal event, on the clock record. -/
def cutEvent (v B z : ℝ) (s : Time) (y : ℤ) (r : Time) : Set Catalogue :=
  {p | ∃ x q : ℤ, q ∈ weightsAt p.1 p.2 r s x y ∧
    z * B < (q : ℝ) - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B)}

/-- All earlier cuts. -/
def allCuts (v B z : ℝ) (s : Time) (y : ℤ) : Set Catalogue :=
  {p | ∃ r : Time, r ≤ s ∧ p ∈ cutEvent v B z s y r}

/-- The measurable reader of one cut, by probes. -/
def probeCut (v B z : ℝ) (s : Time) (y : ℤ) (r : Time) (hrs : r ≤ s) : Set Catalogue :=
  ⋃ x : ℤ, ⋃ q : ℤ, {p | z * B < (q : ℝ) - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B) ∧
    probe ⟨(r, s), hrs⟩ x y q p}

lemma probeCut_meas (v B z : ℝ) (s : Time) (y : ℤ) (r : Time) (hrs : r ≤ s) :
    MeasurableSet (probeCut v B z s y r hrs) := by
  refine MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun q => ?_
  by_cases hc : z * B < (q : ℝ) - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B)
  · simp only [hc, true_and]
    exact probe_meas _ x y q
  · simp only [hc, false_and, ofPred_false]
    exact MeasurableSet.empty

lemma probeCut_iff {v B z : ℝ} {s : Time} {y : ℤ} {r : Time} (hrs : r ≤ s) {p : Catalogue}
    (hn : good p.1) : p ∈ probeCut v B z s y r hrs ↔ p ∈ cutEvent v B z s y r := by
  obtain ⟨n, b⟩ := p
  constructor
  · intro hp
    simp only [probeCut, mem_iUnion, mem_ofPred_eq] at hp
    obtain ⟨x, q, hc, hq⟩ := hp
    obtain ⟨a, ha, hqa⟩ := (probe_iff hn).mp hq
    refine ⟨x, a, ha, ?_⟩
    have : (q : ℝ) ≤ a := by exact_mod_cast hqa
    linarith
  · rintro ⟨x, q, hq, hc⟩
    simp only [probeCut, mem_iUnion, mem_ofPred_eq]
    exact ⟨x, q, hc, (probe_iff hn).mpr ⟨q, hq, le_rfl⟩⟩

/-- The countable reader of all cuts. -/
def ratCuts (v B z : ℝ) (s : Time) (y : ℤ) : Set Catalogue :=
  ⋃ r ∈ cuts s, if h : r ≤ s then probeCut v B z s y r h else ∅

lemma ratCuts_meas (v B z : ℝ) (s : Time) (y : ℤ) : MeasurableSet (ratCuts v B z s y) := by
  refine MeasurableSet.biUnion (cuts_countable s) fun r _ => ?_
  by_cases h : r ≤ s
  · simp only [h, dite_true]
    exact probeCut_meas v B z s y r h
  · simp only [h, dite_false]
    exact MeasurableSet.empty

/-- Raise a cut to a nearby countable one. A ring at the old cut r is
outside both windows (r,s] and (r',s]; the new cut r' is strictly below
every step time of the route; the strict inequality survives a small move. -/
lemma allCuts_iff {v B z : ℝ} {s : Time} {y : ℤ} {p : Catalogue} (hn : good p.1) :
    p ∈ allCuts v B z s y ↔ p ∈ ratCuts v B z s y := by
  constructor
  · rintro ⟨r, hrs, x, q, ⟨cs, hR⟩, hc⟩
    rcases hrs.lt_or_eq with hlt | heq
    · obtain ⟨ε, hε, H⟩ := route_later hR (fun v hv => hv.1)
      set g := (q : ℝ) - ((s : ℝ) - r) * v + |(x : ℝ) - y| / (2 * B) - z * B with hg
      have hg0 : 0 < g := by rw [hg]; linarith
      let δ : Time := (g / (|v| + 1)).toNNReal
      have hδ : 0 < δ := Real.toNNReal_pos.mpr (div_pos hg0 (by positivity))
      obtain ⟨r', hr'c, h1, h2, h3⟩ := exists_cut hlt (lt_min hε hδ)
      have hR' := H r' h1 (h2.trans_le (add_le_add_right (min_le_left _ _) r))
      have e : Ioc r s ∩ Ioi r' = Ioc r' s := by
        ext u
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
        constructor
        · rintro ⟨⟨-, h⟩, h'⟩
          exact ⟨h', h⟩
        · rintro ⟨h, h'⟩
          exact ⟨⟨h1.trans h, h'⟩, h⟩
      rw [e] at hR'
      refine mem_biUnion hr'c ?_
      simp only [h3, dite_true]
      refine (probeCut_iff h3 hn).mpr ⟨x, q, ⟨cs, hR'⟩, ?_⟩
      -- the move r' - r is below g / (|v| + 1)
      have hd : (r' : ℝ) - r < g / (|v| + 1) := by
        have h4 : r' < r + δ := h2.trans_le (add_le_add_right (min_le_right _ _) r)
        have h5 : ((r + δ : Time) : ℝ) = r + g / (|v| + 1) := by
          rw [NNReal.coe_add, Real.coe_toNNReal _ (div_pos hg0 (by positivity)).le]
        have := (NNReal.coe_lt_coe.mpr h4)
        rw [h5] at this
        linarith
      have hd0 : 0 ≤ (r' : ℝ) - r := by
        have := NNReal.coe_lt_coe.mpr h1
        linarith
      have hv1 : ((r' : ℝ) - r) * |v| ≤ g / (|v| + 1) * |v| :=
        mul_le_mul_of_nonneg_right hd.le (abs_nonneg v)
      have hv2 : g / (|v| + 1) * |v| < g := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg v]
      have hv3 : -(((r' : ℝ) - r) * |v|) ≤ ((r' : ℝ) - r) * v := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le v) hd0
      linarith
    · subst heq
      refine mem_biUnion (mem_insert r _) ?_
      simp only [le_refl, dite_true]
      exact (probeCut_iff le_rfl hn).mpr ⟨x, q, ⟨cs, hR⟩, hc⟩
  · intro hp
    simp only [ratCuts, mem_iUnion] at hp
    obtain ⟨r, -, hp⟩ := hp
    by_cases h : r ≤ s
    · simp only [h, dite_true] at hp
      exact ⟨r, h, (probeCut_iff h hn).mp hp⟩
    · simp [h] at hp

/-- The interval event on the clock record, centred at a site. -/
def intervalCat (v B z : ℝ) (T : Time) (y : ℤ) : Set Catalogue :=
  {p | ∃ r : Time, r ≤ T ∧ ∃ x y' q : ℤ, |(y' : ℝ) - y| ≤ B ^ 2 ∧
    q ∈ weightsAt p.1 p.2 r T x y' ∧
    z * B < (q : ℝ) - ((T : ℝ) - r) * v + |(x : ℝ) - y'| / (2 * B)}

/-- Translation by a = T − s: a terminal violation of the restarted record at
the horizon s is an interval violation of the original record at T. -/
lemma shift_cuts {v B z : ℝ} {s T : Time} {y : ℤ} {n : Counts} {b : Marks} (hn : regular n)
    (hs : s ≤ T) (h : resumeAt (T - s) (n, b) ∈ allCuts v B z s y) :
    (n, b) ∈ intervalCat v B z T y := by
  obtain ⟨r, hrs, x, q, ⟨cs, hR⟩, hc⟩ := h
  set a := T - s with ha
  have hR' := route_restore (b := b) hn (moved_closed a r s) hR
  have has : a + s = T := tsub_add_cancel_of_le hs
  rw [has] at hR'
  refine ⟨a + r, ?_, x, y, q, by simp [sq_nonneg], ⟨cs, hR'⟩, ?_⟩
  · rw [← has]
    exact add_le_add_right hrs a
  · have e : ((T : ℝ) - ((a + r : Time) : ℝ)) = (s : ℝ) - r := by
      rw [NNReal.coe_add, ← has, NNReal.coe_add]
      ring
    rw [e]
    exact hc

end Translation

open Graphical Cell Translation

/-- `PenaltyTranslation`. -/
theorem penaltyTranslation : PenaltyTranslation.{u} := by
  intro α Ω _ P _ D B t₀ C c hm hB hC hc h
  have hI := cell_inputs hm
  let X : Ω → Catalogue := recordOf D.N (marks ∘ D.A)
  have hX : Measurable X := record_meas hI
  have hgood : ∀ᵐ ω ∂P, good (D.N ω) := (search_event hI.1).mono fun _ h => h.1
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈t₀⌉₊] with t ht s hs y z hz
  set T : Time := 2 * (t : Time) with hT
  have hTr : (T : ℝ) = ((2 * t : ℕ) : ℝ) := by rw [hT]; push_cast; ring
  have hBT : D.B (2 * t) = B T := by rw [hB, hTr]
  have hT0 : t₀ ≤ (T : ℝ) := by
    have h1 : t₀ ≤ (t : ℝ) := (Nat.le_ceil t₀).trans (by exact_mod_cast ht)
    rw [hTr]
    push_cast
    linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  set b0 := D.B (2 * t)
  set a := T - s
  have hpen : penaltyEvent D s y b0 z = X ⁻¹' allCuts D.v b0 z s y := by
    ext ω
    simp only [penaltyEvent, distance, mem_ofPred_eq, mem_preimage, allCuts, cutEvent, X, recordOf,
      comp_apply]
  have hint : X ⁻¹' intervalCat D.v b0 z T y = Cell.intervalEvent D.N D.A D.v B T y z := by
    ext ω
    simp only [intervalCat, Cell.intervalEvent, mem_ofPred_eq, mem_preimage, X, recordOf,
      comp_apply, hBT]
  have hid := (cut_inputs hI a).2
  rw [hpen]
  calc P.real (X ⁻¹' allCuts D.v b0 z s y)
      ≤ P.real (X ⁻¹' ratCuts D.v b0 z s y) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hgood] with ω hω hp
        exact (allCuts_iff hω).mp hp
    _ = P.real ((resumeAt a ∘ X) ⁻¹' ratCuts D.v b0 z s y) := by
        rw [← map_measureReal_apply hX (ratCuts_meas _ _ _ _ _),
          ← map_measureReal_apply ((resume_meas a).comp hX) (ratCuts_meas _ _ _ _ _), hid.map_eq]
    _ ≤ P.real (X ⁻¹' intervalCat D.v b0 z T y) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hgood] with ω hω hp
        have hg : good (resumeAt a (X ω)).1 := elapsed_good hω a
        exact shift_cuts hω.1 hs ((allCuts_iff hg).mpr hp)
    _ ≤ C * Real.exp (-c * z) := by
        rw [hint, neg_mul]
        exact h T hT0 y z hz

end TetrominoDeposition.Endgame
