/-
Le Chen. L:mix-shell, paths that start in the layer just after a time -t. Such a path does not
see the launches at -t. Its first site has no launch shortly after -t, so the start can be
moved to a layer just before a later time. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.Paths
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Shells.Variables.PathCost
import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Graphical (Counts Time good regular)
open Cell (AxisZ Bits storeField fieldOf)
open Shells (History Layer Endpoints Launch RegularAxis Cutting IsLayer time)
open Ring.Confined (traceLine)

variable {n : Counts} {b : Bits} {Y : AxisZ} {s t : Time} {p : History} {x y q : ℤ} {V : Set ℤ}
  {c : Layer}

/-- Shortly before t there is no launch at finitely many given sites. -/
lemma quiet_gap (hn : regular n) (F : Finset ℤ) (hst : s < t) :
    ∃ u, s ≤ u ∧ u < t ∧ ∀ i ∈ F, ∀ r, u < r → r < t → ¬ Graphical.ring n i r := by
  have hf : (⋃ i ∈ F, {r | r ≤ t ∧ Graphical.ring n i r}).Finite :=
    F.finite_toSet.biUnion fun i _ => (hn i).2.2.2.1 t
  let T := insert s (hf.toFinset.filter (· < t))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.max' hT, T.le_max' _ (Finset.mem_insert_self _ _), ?_, fun i hi r h1 h2 hr => ?_⟩
  · refine (T.max'_lt_iff hT).2 fun r hr => ?_
    rcases Finset.mem_insert.1 hr with rfl | hr
    exacts [hst, (Finset.mem_filter.1 hr).2]
  · refine h1.not_ge (T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, h2⟩)))
    rw [Set.Finite.mem_toFinset]
    exact mem_biUnion hi ⟨h2.le, hr⟩

/-- Launches on the negative side are those of the clocks of the second half. -/
lemma launch_ring (hn : regular n) (hY : Y.2 = storeField (fieldOf n b)) {r : ℝ} {i : ℤ} {e : Bool}
    (hr : r ≤ 0) (h : Launch Y r (i,e)) : Graphical.ring n i (-r).toNNReal := by
  unfold Launch at h
  dsimp only at h
  rw [abs_of_nonpos hr] at h
  simp only [hr.not_gt, ite_false, hY] at h
  exact ((Cell.stream_ring hn (e := e) (b := b)).1 h).1

/-- As long as the first site has no launch, the path takes no step. -/
lemma first_step (hp : p.Valid Y none)
    (hq : ∀ r e, Launch Y r (p.start,e) → p.first ≤ Shells.before r → ¬ Shells.after r ≤ c) :
    ∀ d ∈ p.steps, c < d.post := by
  have hlt (r : ℝ) : Shells.before r < Shells.after r :=
    Shells.Diameter.splice_before_lt_after r
  rcases hs : p.steps with _ | ⟨d, L⟩
  · simp
  have key : c < d.post := by
    obtain ⟨-, -, a, ha, hr⟩ := hp.2.2.2.2.1 d (by rw [hs]; exact List.mem_cons_self)
    rcases hr with ⟨r, e, hl, rfl, hd, -⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
    · have : p.site (Shells.before r) = p.start := by
        have hd' : ¬ d.post ≤ Shells.before r := by rw [hd]; exact (hlt r).not_ge
        simp only [History.site, hs, List.takeWhile_cons, hd', decide_false, List.length_nil,
          Bool.false_eq_true, ite_false]
        cases p.word <;> rfl
      rw [this] at hl
      rw [hd]
      exact not_le.1 (hq r e hl ha)
    · cases h
    · cases h
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact key
  · have := hp.2.2.2.1
    rw [hs] at this
    exact key.trans (List.rel_of_pairwise_cons this he)

lemma site_quiet (h : ∀ d ∈ p.steps, c < d.post) : p.site c = p.start := by
  have : p.steps.takeWhile (fun d => decide (d.post ≤ c)) = [] := by
    rcases hs : p.steps with _ | ⟨d, L⟩
    · rfl
    · have := h d (by rw [hs]; exact List.mem_cons_self)
      simp [this.not_ge]
  simp only [History.site, this, List.length_nil]
  cases p.word <;> rfl

lemma reward_quiet (h : ∀ d ∈ p.steps, c < d.post) (a : Layer) : (p.restrict a c).reward = 0 := by
  have : (p.restrict a c).steps = [] :=
    List.filter_eq_nil_iff.2 fun d hd => by simp [(h d hd).not_ge]
  simp [History.reward, this]

/-- No launch of the site x between the layers just after -t and just before -u. -/
lemma no_launch (hn : regular n) (hY : Y.2 = storeField (fieldOf n b)) {u : Time}
    (hq : ∀ r, u < r → r < t → ¬ Graphical.ring n x r) (r : ℝ) (e : Bool)
    (hl : Launch Y r (x,e)) (h1 : Shells.after (-(t:ℝ)) ≤ Shells.before r) :
    ¬ Shells.after r ≤ Shells.before (-(u:ℝ)) := by
  intro h2
  have key {r₁ r₂ : ℝ} (h : Shells.after r₁ ≤ Shells.before r₂) : r₁ < r₂ := by
    rcases Prod.Lex.le_iff.1 h with h | ⟨_, h⟩
    exacts [h, absurd h (show ¬ (2 : Fin 3) ≤ 0 by decide)]
  have a1 := key h1
  have a2 := key h2
  have hr : 0 ≤ -r := by linarith [u.coe_nonneg]
  refine hq (-r).toNNReal ?_ ?_ (launch_ring hn hY (by linarith) hl)
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr]; linarith
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr]; linarith

lemma after_lt_before {r r' : ℝ} (h : r < r') : Shells.after r ≤ Shells.before r' :=
  Prod.Lex.le_iff.2 (.inl h)

theorem trace_after (hc : Cutting Y) (hn : good n) (hY : Y.2 = storeField (fieldOf n b))
    (hst : s < t)
    (hp : Endpoints Y none (Shells.after (-(t:ℝ))) (Shells.before (-(s:ℝ))) x y p) :
    ∃ V, traceLine n b s (Ioo s t) x y p.reward V := by
  obtain ⟨u, hsu, hut, hq⟩ := quiet_gap hn.1 {x} hst
  replace hq := hq x (Finset.mem_singleton_self x)
  obtain ⟨⟨hp, h1, h2⟩, rfl, rfl⟩ := hp
  have hu : IsLayer none (Shells.before (-(u:ℝ))) := .inl rfl
  have l1 : p.first ≤ Shells.before (-(u:ℝ)) := by
    rw [h1]; exact after_lt_before (neg_lt_neg (NNReal.coe_lt_coe.2 hut))
  have l2 : Shells.before (-(u:ℝ)) ≤ p.last := by
    rw [h2]
    exact Prod.Lex.toLex_mono ⟨neg_le_neg (NNReal.coe_le_coe.2 hsu), le_rfl⟩
  have st := first_step (c := Shells.before (-(u:ℝ))) hp fun r e hl h =>
    no_launch hn.1 hY hq r e hl (h1 ▸ h)
  obtain ⟨hr, hs, hf⟩ := Shells.Diameter.splice_restrict hc hp hu hp.2.1 ⟨l1, l2, le_rfl⟩
  have hw := Shells.Diameter.splice_reward_cut hc hp ⟨hu, l1, l2⟩
  rw [reward_quiet st, zero_add] at hw
  rw [site_quiet st] at hs
  obtain ⟨V, h⟩ := history_trace hn hY hsu ⟨h2 ▸ hr, hs, hf⟩
  refine ⟨V, hw ▸ (Ring.Confined.route_window (w := Ioc s u) (w' := Ioo s t)
    fun r hr => ?_).1 h⟩
  exact ⟨fun h => ⟨h.1, h.2.trans_lt hut⟩, fun h => ⟨h.1, not_lt.1 fun k => hq r k h.2 hr⟩⟩

theorem after_trace (hr : RegularAxis Y) (hc : Cutting Y) (hn : good n)
    (hY : Y.2 = storeField (fieldOf n b)) (hst : s < t) (h : traceLine n b s (Ioo s t) x y q V) :
    ∃ p, Endpoints Y none (Shells.after (-(t:ℝ))) (Shells.before (-(s:ℝ))) x y p ∧
      p.reward = q := by
  obtain ⟨u, hsu, hut, hq⟩ := quiet_gap hn.1 {x} hst
  replace hq := hq x (Finset.mem_singleton_self x)
  have h' : traceLine n b s (Ioc s u) x y q V :=
    (Ring.Confined.route_window (w := Ioo s t) (w' := Ioc s u) fun r hr =>
      ⟨fun h => ⟨h.1, not_lt.1 fun k => hq r k h.2 hr⟩,
      fun h => ⟨h.1, h.2.trans_lt hut⟩⟩).1 h
  obtain ⟨p, hp, rfl⟩ := trace_history hn hY hsu h'
  obtain ⟨p₀, hp₀, -⟩ := Shells.Variables.stay hr (.inr (.inl rfl)) (.inl rfl)
    (after_lt_before (neg_lt_neg (NNReal.coe_lt_coe.2 hut))) x 0
  refine ⟨p₀.join p, Shells.Variables.join_endpoints hc hp₀ hp, ?_⟩
  obtain ⟨⟨v0, f0, l0⟩, s0, -⟩ := hp₀
  have st := first_step (c := Shells.before (-(u:ℝ))) v0 fun r e hl h =>
    no_launch hn.1 hY hq r e (s0 ▸ hl) (f0 ▸ h)
  have hz : p₀.steps = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd =>
    (st d hd).not_ge (l0 ▸ (v0.2.2.2.2.1 d hd).2.1)
  rw [Shells.Diameter.splice_join_reward]
  simp [History.reward, hz]

end TetrominoDeposition.Mix.Shell
