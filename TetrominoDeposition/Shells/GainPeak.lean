/-
Le Chen. The largest subcost of a path is read at countably many layers. A connection
with a bounded largest subcost is an event of its time slab. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.ForceEvent
public import TetrominoDeposition.Shells.GainMove
public import TetrominoDeposition.Shells.RepeatTarget
public import TetrominoDeposition.Shells.Variables.PathMatch

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.GainPeak

open Cell (AxisZ)
open Diameter
open GainMove (Tagged tagged)
open Variables (time_mono)

variable {X Y : AxisZ} {a b c d : Layer} {p : History} {v r : ℝ}

lemma reward_nonneg (h : Tagged p) (c d : Layer) : 0 ≤ (p.restrict c d).reward := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
  obtain ⟨z,hz,hm⟩ := h s (List.mem_of_mem_filter hs)
  simp only [Decision.reward,hz]
  rw [(Cell.cell_data z.2).2.2 _ hm]
  split <;> decide

/-- The next earlier probe with the same completed steps. -/
lemma probe_down (hX : RegularAxis X) (hp : p.Across X none a b) (hc : p.On none c) :
    ∃ j, a ≤ probe a b j X ∧ probe a b j X ≤ c ∧
      ∀ s ∈ p.steps, s.post ≤ c → s.post ≤ probe a b j X := by
  classical
  let F := insert a ((p.steps.map Decision.post).toFinset.filter (· ≤ c))
  have ha : a ∈ F := Finset.mem_insert_self _ _
  have hs : ∀ s ∈ p.steps, s.post ≤ c → s.post ≤ F.max' ⟨a,ha⟩ := fun s hs h =>
    F.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hs),h⟩))
  have h1 : a ≤ F.max' ⟨a,ha⟩ := F.le_max' _ ha
  obtain ⟨j,hj⟩ : ∃ j, probe a b j X = F.max' ⟨a,ha⟩ ∧ F.max' ⟨a,ha⟩ ≤ c := by
    rcases Finset.mem_insert.mp (F.max'_mem ⟨a,ha⟩) with h | h
    · exact ⟨.inl false,h.symm,h.trans_le (hp.2.1.symm.trans_le hc.2.1)⟩
    obtain ⟨h2,h3⟩ := Finset.mem_filter.mp h
    obtain ⟨s,hs',he⟩ := List.mem_map.mp (List.mem_toFinset.mp h2)
    obtain ⟨-,-,x,-,hq⟩ := hp.1.2.2.2.2.1 s hs'
    obtain ⟨u,e,hl,-,hu,-⟩ := PanelShift.required_launch hq
    obtain ⟨j,hj⟩ := (probe_launch hX hl a b).2
    exact ⟨j,hj.trans (hu.symm.trans he),h3⟩
  exact ⟨j,by rw [hj.1]; exact h1,by rw [hj.1]; exact hj.2,by rw [hj.1]; exact hs⟩

/-- The last probe before the next step. -/
lemma probe_up (hX : RegularAxis X) (hp : p.Across X none a b) (hd : p.On none d) :
    ∃ j, d ≤ probe a b j X ∧ probe a b j X ≤ b ∧
      ∀ s ∈ p.steps, s.post ≤ probe a b j X → s.post ≤ d := by
  classical
  let G := insert b (((p.steps.filter fun s => decide (d < s.post)).map
    fun s => before (time s.post)).toFinset)
  have hb : b ∈ G := Finset.mem_insert_self _ _
  have post : ∀ s ∈ p.steps, ∃ u e, Launch X u e ∧ s.post = after u := by
    intro s hs
    obtain ⟨-,-,x,-,hq⟩ := hp.1.2.2.2.2.1 s hs
    obtain ⟨u,e,hl,-,hu,-⟩ := PanelShift.required_launch hq
    exact ⟨u,_,hl,hu⟩
  have low : ∀ g ∈ G, d ≤ g ∧ ∃ j, probe a b j X = g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | h
    · exact ⟨hd.2.2.trans_eq hp.2.2,.inl true,rfl⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hs
    obtain ⟨u,e,hl,hu⟩ := post s h1
    rw [hu] at h2 ⊢
    refine ⟨?_,(probe_launch hX hl a b).1⟩
    have h3 : d < after u := of_decide_eq_true h2
    change d ≤ before u
    rcases hd.1 with h | h | h
    · rw [h] at h3 ⊢
      exact Prod.Lex.toLex_mono (Prod.mk_le_mk.mpr ⟨time_mono h3.le,le_rfl⟩)
    · rw [h] at h3 ⊢
      rcases Prod.Lex.toLex_lt_toLex.mp h3 with h4 | h4
      · exact Prod.Lex.toLex_le_toLex.mpr (.inl h4)
      · exact absurd h4.2 (lt_irrefl _)
    · exact absurd rfl h.1
  obtain ⟨h1,j,hj⟩ := low _ (G.min'_mem ⟨b,hb⟩)
  refine ⟨j,by rw [hj]; exact h1,by rw [hj]; exact G.min'_le _ hb,fun s hs h => ?_⟩
  by_contra h2
  obtain ⟨u,e,-,hu⟩ := post s hs
  have h3 : before u ∈ G := Finset.mem_insert_of_mem (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs,decide_eq_true (not_le.mp h2)⟩,by rw [hu]; rfl⟩))
  rw [hj,hu] at h
  exact absurd (h.trans (G.min'_le _ h3)) (not_le.mpr (splice_before_lt_after u))

/-- The largest subcost is attained between two probes. -/
lemma peak_iff (hX : RegularAxis X) (hp : p.Across X none a b) :
    PeakAtMost v r p ↔ 0 ≤ r ∧ ∀ j k, a ≤ probe a b j X → probe a b k X ≤ b →
      probe a b j X ≤ probe a b k X →
        (p.restrict (probe a b j X) (probe a b k X)).cost v ≤ r := by
  have ha : IsLayer none a := hp.2.1 ▸ hp.1.1
  have hb : IsLayer none b := hp.2.2 ▸ hp.1.2.1
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun j k h1 h2 h3 => h _ _ ⟨probe_isLayer ha hb j X,?_⟩
      ⟨probe_isLayer ha hb k X,?_⟩ h3⟩
    · rw [hp.2.1,hp.2.2]; exact ⟨h1,h3.trans h2⟩
    · rw [hp.2.1,hp.2.2]; exact ⟨h1.trans h3,h2⟩
  rintro ⟨hr,h⟩
  refine ⟨hr,fun c d hc hd hcd => ?_⟩
  have h0 := reward_nonneg (tagged hp.1) c d
  have hdur : 0 ≤ time d - time c := sub_nonneg.mpr (time_mono hcd)
  rcases le_or_gt v 0 with hv | hv
  · refine le_trans ?_ hr
    have h1 : v * (time d - time c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv hdur
    have h2 : (0:ℝ) ≤ ((p.restrict c d).reward:ℝ) := by exact_mod_cast h0
    change v * (time d - time c) - ((p.restrict c d).reward:ℝ) ≤ 0
    linarith
  obtain ⟨j,h1,h2,h3⟩ := probe_down hX hp hc
  obtain ⟨k,h4,h5,h6⟩ := probe_up hX hp hd
  refine le_trans ?_ (h j k h1 h5 (h2.trans (hcd.trans h4)))
  have he : (p.restrict c d).reward =
      (p.restrict (probe a b j X) (probe a b k X)).reward := by
    simp only [History.reward,History.restrict]
    congr 2
    refine List.filter_congr fun s hs => ?_
    refine decide_eq_decide.mpr (and_congr ?_ ⟨fun h => h.trans h4,h6 s hs⟩)
    rw [← not_le,← not_le]
    exact not_congr ⟨h3 s hs,fun h => h.trans h2⟩
  have h7 := time_mono h2
  have h8 := time_mono h4
  change v * (time d - time c) - ((p.restrict c d).reward:ℝ) ≤
    v * (time (probe a b k X) - time (probe a b j X)) - (_:ℤ)
  rw [he]
  have : v * (time d - time c) ≤ v * (time (probe a b k X) - time (probe a b j X)) :=
    mul_le_mul_of_nonneg_left (by linarith) hv.le
  linarith

lemma restrict_read (a b : Layer) (i : Script) {c d : AxisZ → Layer} (hc : LayerRead c)
    (hd : LayerRead d) :
    Measurable (fun X => ((readHistory a b i X).restrict (c X) (d X)).reward) := by
  classical
  simp only [History.reward,History.restrict,readHistory]
  induction i.2 with
  | nil => exact measurable_const
  | cons e l ih =>
    have he : MeasurableSet {X | c X < (readDecision X e).post ∧ (readDecision X e).post ≤ d X} :=
      (hc.lt (read_post e)).inter ((read_post e).le hd)
    let k (X : AxisZ) := (((l.map (readDecision X)).filter
      fun s => decide (c X < s.post ∧ s.post ≤ d X)).map Decision.reward).sum
    have hm : Measurable (fun X => if c X < (readDecision X e).post ∧
        (readDecision X e).post ≤ d X then (readDecision default e).reward + k X else k X) :=
      Measurable.ite he (measurable_const.add ih) ih
    convert! hm using 1
    funext X
    by_cases h : c X < (readDecision X e).post ∧ (readDecision X e).post ≤ d X
    · simp only [List.map_cons,List.filter_cons,h,and_self,decide_true,↓reduceIte,List.sum_cons,k]
      rfl
    · simp only [List.map_cons,List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,k]

/-- L:tt-repeat tests a measurable event. -/
theorem joined_read (v a s r : ℝ) (A B J : Set ℤ) :
    ∃ E, Reads (JoinedIn v a s r A B J) E := by
  let x := before a
  let y := before (a+s)
  have key : Visible id (fun X => ∃ i, X ∈ readSet x y i ∧ (readHistory x y i X).start ∈ A ∧
      (readHistory x y i X).finish ∈ B ∧ (∀ j, probe x y j X ∈ Icc x y →
        (readHistory x y i X).site (probe x y j X) ∈ J) ∧
      0 ≤ r ∧ ∀ j k, x ≤ probe x y j X → probe x y k X ≤ y → probe x y j X ≤ probe x y k X →
        ((readHistory x y i X).restrict (probe x y j X) (probe x y k X)).cost v ≤ r) := by
    refine Visible.ex fun i => (Visible.of_meas (readSet_meas x y i)).and
      ((Visible.of_meas ((read_start x y i) (to_countable A).measurableSet)).and
      ((Visible.of_meas ((read_finish x y i) (to_countable B).measurableSet)).and
      ((Visible.all fun j => ?_).and
      ((Visible.const _).and (Visible.all fun j => Visible.all fun k => ?_)))))
    · exact (Visible.of_meas ((probe_read x y j).inside x y)).imp
        (Visible.of_meas ((read_site x y i (probe_read x y j)) (to_countable J).measurableSet))
    · refine (Visible.of_meas ((layer_const x).le (probe_read x y j))).imp
        ((Visible.of_meas ((probe_read x y k).le (layer_const y))).imp
        ((Visible.of_meas ((probe_read x y j).le (probe_read x y k))).imp
        (Visible.of_meas (measurableSet_le (Measurable.sub (measurable_const.mul
          ((probe_read x y k).1.sub (probe_read x y j).1)) ?_) measurable_const))))
      exact (measurable_of_countable (fun n : ℤ => (n:ℝ))).comp
        (restrict_read x y i (probe_read x y j) (probe_read x y k))
  refine key.congr fun X hX => ⟨?_,?_⟩
  · rintro ⟨i,hi,h1,h2,h3,h4⟩
    have hp := readHistory_valid hX hi
    exact ⟨_,hp,h1,h2,(Interior.cyl_confines_iff hX hp).mpr h3,(peak_iff hX hp).mpr h4⟩
  · rintro ⟨p,hp,h1,h2,h3,h4⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hX).mp hp
    exact ⟨i,hi,h1,h2,(Interior.cyl_confines_iff hX hp).mp h3,(peak_iff hX hp).mp h4⟩

/-- It depends on the arrivals of its box only. -/
theorem joined_local {a s : ℝ} {A B J : Set ℤ} {D : Region} (h1 : D.lo ≤ a) (h2 : a+s ≤ D.hi)
    (h3 : J ⊆ D.sites) {E : Set AxisZ} (hE : Reads (JoinedIn v a s r A B J) E) :
    D.Local (fun X => X ∈ E) := by
  have key : ∀ X Y, (∀ t ∈ Icc D.lo D.hi, ∀ z : Cell.Tag, z.1 ∈ D.sites →
      (Launch X t z ↔ Launch Y t z)) → JoinedIn v a s r A B J X → JoinedIn v a s r A B J Y := by
    rintro X Y he ⟨p,hp,h4,h5,hc,h6⟩
    refine ⟨p,Interior.cyl_persist hp hc fun t ht z hz => ?_,h4,h5,hc,h6⟩
    exact he t ⟨h1.trans ht.1,ht.2.trans h2⟩ z (h3 hz)
  intro X Y hX hY he
  refine propext ((hE.2 X hX).trans (Iff.trans ⟨key X Y he,key Y X ?_⟩ (hE.2 Y hY).symm))
  exact fun t ht z hz => (he t ht z hz).symm

lemma joined_univ (v a s r : ℝ) (A B : Set ℤ) (X : AxisZ) :
    JoinedIn v a s r A B univ X ↔ Joined v a s r A B X := by
  constructor
  · rintro ⟨p,h1,h2,h3,-,h4⟩; exact ⟨p,h1,h2,h3,h4⟩
  · rintro ⟨p,h1,h2,h3,h4⟩; exact ⟨p,h1,h2,h3,fun _ _ => mem_univ _,h4⟩

end TetrominoDeposition.Shells.GainPeak
