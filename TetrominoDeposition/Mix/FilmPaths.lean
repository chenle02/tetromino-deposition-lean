/-
Le Chen. L:mix-repeat, from one copy of the clocks to the film. A path of the film between two
ordinary layers at negative times is a route of the second record over the launch times
between these layers, with the same steps, ends and reward. The first steps determine such a
route. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RepeatTarget
public import TetrominoDeposition.Shells.HistoryJoin.Passage
public import TetrominoDeposition.Shells.PassageAgreement.Triples
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Mix.Repeated

open Graphical
open Shells Shells.PassageAgreement
open Shells.Variables (cut_endpoints)
open Shells.CuttingPlanarity (cutting step_bounds site_initial)

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a c : Layer} {s : Time}
  {x y y' q q' : ℤ} {cs cs' ds ds' : List ℤ} {w w' : Set Time} {p : History}

/-- The launch times between two layers. -/
def span (a c : Layer) : Set Time := {t | a ≤ pre t ∧ post t ≤ c}

/-- `stepsOn` for one record, with the earliest time in place of the age. -/
def Steps (n : Counts) (b : Cell.Bits) (s : Time) (w : Set Time) (cs : List ℤ) (x y q : ℤ) :
    Prop :=
  ∃ (z q₁ q₂ : ℤ) (c₁ c₂ : List ℤ),
    Route n (Cell.marks b) s x (w ∩ Ioi s) c₁ z q₁ ∧
    Route n (Cell.marks b) s z (w ∩ {s}) c₂ y q₂ ∧ cs = c₁ ++ c₂ ∧ q = q₁ + q₂

/-- Two sets of times are the same for the clocks n. -/
def Same (n : Counts) (w w' : Set Time) : Prop := ∀ t i, ring n i t → (t ∈ w ↔ t ∈ w')

lemma Same.symm (h : Same n w w') : Same n w' w := fun t i hr => (h t i hr).symm

lemma Same.inter (h : Same n w w') (v : Set Time) : Same n (w ∩ v) (w' ∩ v) :=
  fun t i hr => and_congr_left' (h t i hr)

lemma route_same (h : Route n (Cell.marks b) s x w cs y q) (hw : Same n w w') :
    Route n (Cell.marks b) s x w' cs y q := by
  cases h with
  | stop none =>
    exact .stop fun v hv hc => none v ((hw v x (Cell.cover_iff.mp hc)).2 hv) hc
  | step hu fire hit last read tail =>
    exact .step ((hw _ _ fire.1).1 hu) fire hit
      (fun v hv hc => last v ((hw v x (Cell.cover_iff.mp hc)).2 hv) hc) read tail

lemma Steps.same (h : Steps n b s w cs x y q) (hw : Same n w w') : Steps n b s w' cs x y q := by
  obtain ⟨z, q₁, q₂, c₁, c₂, h₁, h₂, h₃⟩ := h
  exact ⟨z, q₁, q₂, c₁, c₂, route_same h₁ (hw.inter _), route_same h₂ (hw.inter _), h₃⟩

/-- The first steps determine a route. -/
lemma route_first (h : Route n (Cell.marks b) s x w cs y q)
    (h' : Route n (Cell.marks b) s x w cs' y' q') (e : cs ++ ds = cs' ++ ds') :
    cs = cs' ∧ y = y' ∧ q = q' := by
  induction h generalizing cs' y' q' with
  | stop none =>
    cases h' with
    | stop _ => exact ⟨rfl, rfl, rfl⟩
    | step hu fire hit _ _ _ => exact absurd ⟨_, _, fire, hit⟩ (none _ hu)
  | step hu fire hit last read tail ih =>
    cases h' with
    | stop none => exact absurd ⟨_, _, fire, hit⟩ (none _ hu)
    | step hu' fire' hit' last' read' tail' =>
      obtain ⟨f₁, rfl⟩ := fire
      obtain ⟨f₂, rfl⟩ := fire'
      obtain ⟨rfl, e'⟩ := List.cons_eq_cons.1 e
      have ht := le_antisymm (last' _ hu ⟨_, _, ⟨f₁, rfl⟩, hit⟩)
        (last _ hu' ⟨_, _, ⟨f₂, rfl⟩, hit'⟩)
      subst ht
      rw [Cell.marks, (Cell.cell_data _).1, Finset.mem_singleton, sub_eq_zero] at hit hit'
      subst hit
      subst hit'
      obtain ⟨rfl, rfl, rfl⟩ := ih tail' e'
      exact ⟨rfl, rfl, rfl⟩

lemma Steps.first (h : Steps n b s w cs x y q) (h' : Steps n b s w cs' x y' q')
    (e : cs ++ ds = cs' ++ ds') : cs = cs' ∧ y = y' ∧ q = q' := by
  obtain ⟨z, q₁, q₂, c₁, c₂, h₁, h₂, rfl, rfl⟩ := h
  obtain ⟨z', q₁', q₂', c₁', c₂', h₁', h₂', rfl, rfl⟩ := h'
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨rfl, rfl, rfl⟩ := route_first h₁ h₁' e
  obtain ⟨rfl, rfl, rfl⟩ := route_first h₂ h₂' (List.append_cancel_left e)
  exact ⟨rfl, rfl, rfl⟩

lemma post_le_post {t r : Time} : post t ≤ post r ↔ r ≤ t := by
  rw [← not_lt, ← not_lt, post_lt_post]

lemma span_pre : span a (pre s) = PassageAgreement.window a s := by
  ext t
  rw [span, PassageAgreement.window, mem_ofPred_eq, mem_ofPred_eq, post_le_pre, and_comm]

lemma span_post : span a (post s) ∩ Ioi s = PassageAgreement.window a s := by
  ext t
  constructor
  · exact fun h => ⟨h.2, h.1.1⟩
  · exact fun h => ⟨⟨h.2, post_le_post.2 h.1.le⟩, h.1⟩

/-- A path that ends just before a time. -/
lemma route_pre (hn : regular n) (hp : p.Across (axis n b u) none a (pre s)) :
    Route n (Cell.marks b) s p.start (PassageAgreement.window a s) p.word p.finish p.reward := by
  obtain ⟨f, l, i, ds⟩ := p
  obtain ⟨hv, h₁, h₂⟩ := hp
  change f = a at h₁
  change l = pre s at h₂
  subst h₁ h₂
  exact to_route hn hv

/-- A path across one time. -/
lemma route_last (hn : regular n) (hp : p.Across (axis n b u) none (pre s) (post s)) :
    Route n (Cell.marks b) s p.start {s} p.word p.finish p.reward := by
  obtain ⟨f, l, i, ds⟩ := p
  obtain ⟨hv, h₁, h₂⟩ := hp
  change f = pre s at h₁
  change l = post s at h₂
  subst h₁ h₂
  have h0 : (⟨pre s, post s, i, ds⟩ : History).site (pre s) = i := site_initial hv
  obtain ⟨-, -, -, ho, hs, hall⟩ := hv
  have key : ∀ d ∈ ds, d.Allowed ∧ ring n i s ∧ d.post = post s ∧
      d.tag = some (i, colour n b i s) := by
    intro d hd
    obtain ⟨h₁, h₂, a', h₃, h₄⟩ := hs d hd
    obtain ⟨-, rfl, -, -⟩ := HistoryJoin.required_only u hn h₃ h₂ h₄
    rw [h0] at h₄
    obtain ⟨k₁, -, k₂, k₃⟩ := HistoryJoin.required_only u hn h₃ h₂ h₄
    exact ⟨h₁, k₁, k₂, k₃⟩
  by_cases hr : ring n i s
  · match ds, ho, hall, key with
    | [], _, hall, _ =>
      obtain ⟨d, hd, -⟩ := hall (pre s) (post s) _ le_rfl le_rfl
        (by rw [h0]; exact required_at hn hr)
      exact absurd hd List.not_mem_nil
    | [d], _, _, key =>
      obtain ⟨h₁, -, h₂, h₃⟩ := key d List.mem_cons_self
      have hread : d.move ∈ readers (Cell.cell (colour n b i s)) := by
        rw [Decision.Allowed, h₃] at h₁
        exact h₁
      have e₁ : (⟨pre s, post s, i, [d]⟩ : History).finish = i + d.move := by
        simp [History.finish, History.site, History.word, h₂, Cell.tracedSites]
      have e₂ : (⟨pre s, post s, i, [d]⟩ : History).reward =
          weight (Cell.cell (colour n b i s)) (i-i) d.move + 0 := by
        simp [History.reward, Decision.reward, h₃]
      rw [e₁, e₂]
      exact .step (a := i) (g := Cell.cell (colour n b i s)) (mem_singleton s) ⟨hr, rfl⟩
        (by simp [(Cell.cell_data _).1]) (fun v hv _ => le_of_eq hv) hread
        (.stop fun v hv => absurd (hv.1.trans hv.2) (lt_irrefl s))
    | d :: e :: _, ho, _, key =>
      have h₁ := (key d List.mem_cons_self).2.2.1
      have h₂ := (key e (List.mem_cons_of_mem _ List.mem_cons_self)).2.2.1
      exact absurd ((List.pairwise_cons.1 ho).1 e List.mem_cons_self)
        (by rw [h₁, h₂]; exact lt_irrefl _)
  · obtain rfl : ds = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd => hr (key d hd).2.1
    exact .stop fun v hv hc => hr (by rw [← mem_singleton_iff.1 hv]; exact Cell.cover_iff.mp hc)

lemma layer_at (hc : IsLayer none c) (h : time c = -(s:ℝ)) : c = pre s ∨ c = post s := by
  rcases hc with e | e | e
  · left; rw [e, h]
  · right; rw [e, h]
  · exact absurd rfl e.1

lemma layer_post (ha : IsLayer none a) (h₁ : ¬ a ≤ pre s) (h₂ : a ≤ post s) : a = post s := by
  have t₁ : -(s:ℝ) ≤ time a := by
    rcases Prod.Lex.toLex_le_toLex.mp (not_le.1 h₁).le with h | h
    · exact h.le
    · exact h.1.le
  have t₂ : time a ≤ -(s:ℝ) := by
    rcases Prod.Lex.toLex_le_toLex.mp h₂ with h | h
    · exact h.le
    · exact h.1.le
  exact (layer_at ha (le_antisymm t₂ t₁)).resolve_left fun e => h₁ e.le

lemma word_join (p p' : History) : (p.join p').word = p.word ++ p'.word := List.map_append

lemma reward_join (p p' : History) : (p.join p').reward = p.reward + p'.reward := by
  rw [History.reward, History.join, List.map_append, List.sum_append]
  rfl

/-- **From a path to its route.** -/
theorem steps_of_path (hn : regular n) (hp : p.Across (axis n b u) none a c)
    (hc : c = pre s ∨ c = post s) :
    Steps n b s (span a c) p.word p.start p.finish p.reward := by
  rcases hc with rfl | rfl
  · refine ⟨_, _, 0, _, [], ?_, .stop ?_, (List.append_nil _).symm, (add_zero _).symm⟩
    · convert route_pre hn hp using 1
      rw [span_pre]
      exact inter_eq_left.2 fun t h => h.1
    · rintro t ⟨h₁, h₂⟩ -
      rw [span_pre] at h₁
      exact h₁.1.ne' h₂
  · have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
    have hac : a ≤ post s := by have := hp.1.2.2.1; rwa [hp.2.1, hp.2.2] at this
    by_cases h : a ≤ pre s
    · have oA : p.On none a := ⟨ha, hp.2.1.le, hac.trans_eq hp.2.2.symm⟩
      have oM : p.On none (pre s) :=
        ⟨pre_layer s, hp.2.1.trans_le h, (pre_lt_post s).le.trans_eq hp.2.2.symm⟩
      have oB : p.On none (post s) := ⟨post_layer s, hp.2.1.trans_le hac, hp.2.2.ge⟩
      have k₁ := cut_endpoints (cutting _) hp.1 oA oM h
      have k₂ := cut_endpoints (cutting _) hp.1 oM oB (pre_lt_post s).le
      have e := (cutting (axis n b u)).2.1 p none hp.1 _ oM
      rw [hp.2.1, hp.2.2] at e
      have e₁ : p.site a = p.start := by rw [← hp.2.1]; exact site_initial hp.1
      have e₂ : p.site (post s) = p.finish := by rw [← hp.2.2]; rfl
      have r₁ := route_pre hn k₁.1
      have r₂ := route_last hn k₂.1
      rw [k₁.2.1, k₁.2.2, e₁] at r₁
      rw [k₂.2.1, k₂.2.2, e₂] at r₂
      have e₃ : span a (post s) ∩ {s} = {s} := inter_eq_right.2 fun t ht => by
        rw [mem_singleton_iff.1 ht]; exact ⟨h, le_rfl⟩
      rw [← span_post] at r₁
      rw [← e₃] at r₂
      refine ⟨_, _, _, _, _, r₁, r₂, ?_, ?_⟩
      · exact (congrArg History.word e.symm).trans (word_join _ _)
      · exact (congrArg History.reward e.symm).trans (reward_join _ _)
    · obtain rfl := layer_post ha h hac
      have hs : p.steps = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd => by
        have := step_bounds hp.1 hd
        rw [hp.2.1, hp.2.2] at this
        exact this.1.not_ge this.2
      have e₁ : p.word = [] := by rw [History.word, hs]; rfl
      have e₂ : p.finish = p.start := by
        rw [History.finish, History.site, e₁]; rfl
      have e₃ : p.reward = 0 := by rw [History.reward, hs]; rfl
      have no : ∀ t, t ∉ span (post s) (post s) := fun t ht =>
        ((pre_lt_post t).trans_le (ht.2.trans ht.1)).false
      rw [e₁, e₂, e₃]
      exact ⟨p.start, 0, 0, [], [], .stop fun t ht => absurd ht.1 (no t),
        .stop fun t ht => absurd ht.1 (no t), rfl, rfl⟩

/-- A path that stays in J visits only sites of J, and conversely. -/
lemma confined_seen (hn : regular n) (hp : p.Across (axis n b u) none a (pre s)) (J : Set ℤ) :
    p.Confined none J ↔ Ring.Lift.seen p.start (Ring.Lift.visits p.start p.word) ⊆ J := by
  obtain ⟨f, l, i, ds⟩ := p
  obtain ⟨hv, h₁, h₂⟩ := hp
  change f = a at h₁
  change l = pre s at h₂
  subst h₁ h₂
  change (path f s i ds).Valid _ _ at hv
  change (path f s i ds).Confined none J ↔ Ring.Lift.seen i (Ring.Lift.visits i (ds.map _)) ⊆ J
  induction ds generalizing f i with
  | nil =>
    have e : Ring.Lift.seen i
        (Ring.Lift.visits i (([] : List Decision).map Decision.move)) = {i} := by
      ext z; simp [Ring.Lift.seen, Ring.Lift.visits]
    rw [e, singleton_subset_iff]
    exact ⟨fun h => h f ⟨hv.1, le_rfl, hv.2.2.1⟩, fun h c _ => h⟩
  | cons d ds ih =>
    obtain ⟨r, hr, -, he, -⟩ := first_action hn hv
    have hp : d.post = post r := congrArg Decision.post he
    have ht := valid_tail hn hv hr hp
    have e : Ring.Lift.seen i (Ring.Lift.visits i ((d :: ds).map Decision.move)) =
        insert i (Ring.Lift.seen (i+d.move) (Ring.Lift.visits (i+d.move) (ds.map Decision.move))) :=
      Ring.Lift.seen_cons _ _ _
    rw [e, insert_subset_iff, ← ih _ _ ht]
    have hf : f ≤ post r := hr.2.trans (pre_lt_post r).le
    constructor
    · intro h
      refine ⟨?_, fun c hc => ?_⟩
      · have := h f ⟨hv.1, le_rfl, hv.2.2.1⟩
        rwa [show (path f s i (d :: ds)).site f = i from site_initial hv] at this
      · have := h c ⟨hc.1, hf.trans hc.2.1, hc.2.2⟩
        rwa [site_post (hp.trans_le hc.2.1)] at this
    · rintro ⟨h₁, h₂⟩ c hc
      rcases lt_or_ge c d.post with h | h
      · rwa [site_before h]
      · rw [site_post h]
        exact h₂ c ⟨hc.1, hp.symm.trans_le h, hc.2.2⟩

end TetrominoDeposition.Mix.Repeated
