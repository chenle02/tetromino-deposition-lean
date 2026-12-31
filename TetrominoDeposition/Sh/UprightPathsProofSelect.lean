/-
Le Chen. I10a. Checking extreme order at all faces by testing the two finite scripts.
P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofScripts
public import TetrominoDeposition.Sh.UprightPathsProofExtremes

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof.Reader

open Graphical Shells Diameter CuttingPlanarity
open Anchor (Face layer axis)

variable {k : ℕ} {pairs : Bool} {w : Problem k} {i : Entry k}

variable {n : Counts} {a b : Layer} {p q : History} {r : Bool}

def leads (r : Bool) (x y : ℤ) : Prop := if r then y ≤ x else x ≤ y

def ahead (r : Bool) (p q : History) : Prop :=
  leads r p.start q.start ∧ ∀ d ∈ unionSteps p q, leads r (p.site d.post) (q.site d.post)

/-- Between two successive recorded posts neither site changes. -/
lemma ahead_iff (hp : path n a b p) (hq : path n a b q) :
    ahead r p q ↔ ∀ c, p.On none c → leads r (p.site c) (q.site c) := by
  constructor
  · rintro ⟨hs,h⟩ c hc
    have ha := hp.2.1.symm.trans_le hc.2.1
    cases r
    · change p.site c ≤ q.site c
      by_contra! hlt
      obtain ⟨d,hd,_,he⟩ := reversal_post hp hq hs ha hlt
      exact he.not_ge (h d hd)
    · change q.site c ≤ p.site c
      by_contra! hlt
      obtain ⟨d,hd,_,he⟩ := reversal_post hq hp hs ha hlt
      exact he.not_ge (h d (by simpa only [unionSteps,List.mem_append,or_comm] using hd))
  · intro h
    constructor
    · have hi := h p.first ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
      rw [site_initial hp.1,hp.2.1,← hq.2.1,site_initial hq.1] at hi
      exact hi
    · intro d hd
      have h₀ : IsLayer none d.post :=
        (List.mem_append.mp hd).elim (step_layer hp.1) (step_layer hq.1)
      have hh := union_bounds hp hq hd
      exact h _ (Anchor.on_path hp h₀ ⟨hh.1.le,hh.2⟩)

lemma seen_post (i : Entry k) (e : Action) :
    Measurable fun w => (hist w i).site (readDecision (axis w.1) e).post := by
  have hpost : Anchor.Probe.Reads (fun z => (readDecision (Anchor.Probe.X z) e).post) :=
    ⟨e.1.stamp_meas.comp Anchor.Probe.meas_X,measurable_const⟩
  exact (Anchor.Probe.site_meas i.2 hpost).comp base_meas

lemma ahead_meas (r : Bool) (i j : Entry k) :
    MeasurableSet {w | ahead r (hist w i) (hist w j)} := by
  have he (w : Problem k) : unionSteps (hist w i) (hist w j) =
      (i.2.2 ++ j.2.2).map (readDecision (axis w.1)) := List.map_append.symm
  simp only [ahead,he,List.forall_mem_map]
  refine (test_const (leads r i.2.1 j.2.1)).inter (test_forall fun e =>
    test_imp (test_const (e ∈ i.2.2 ++ j.2.2)) ?_)
  cases r
  · exact measurableSet_le (seen_post i e) (seen_post j e)
  · exact measurableSet_le (seen_post j e) (seen_post i e)

def outer (r : Bool) (w : Problem k) (i : Entry k) : Prop :=
  highest false w i ∧ ∀ j, highest false w j → ahead r (hist w i) (hist w j)

lemma outer_meas (r : Bool) (i : Entry k) : MeasurableSet {w | outer r w i} :=
  (highest_meas _ _).inter (test_forall fun j => test_imp (highest_meas _ j) (ahead_meas r i j))

lemma highest_win (hn : good w.1) (h : highest false w i) :
    contender w.1 (lo w) (hi w) (price false (dataAt w)) 0 (hist w i) :=
  wins_iff.mpr ⟨(sound hn h.1).1,_,(sound hn h.1).2,is_max hn h⟩

lemma win_entry (hn : good w.1) (hp : contender w.1 (lo w) (hi w) (price false (dataAt w)) 0 p) :
    ∃ i, highest false w i ∧ hist w i = p := by
  obtain ⟨hpath,v,hf,hm⟩ := wins_iff.mp hp
  obtain ⟨i,ha,he,rfl⟩ := complete hn hpath hf
  exact ⟨i,reaches hn ha hm,he⟩

lemma outer_extreme (hn : good w.1) (h : outer r w i) :
    extreme w.1 (lo w) (hi w) (price false (dataAt w)) r (hist w i) := by
  refine ⟨highest_win hn h.1,?_⟩
  intro q hq
  obtain ⟨j,hj,rfl⟩ := win_entry hn hq
  exact (ahead_iff (sound hn h.1.1).1 hq.1).mp (h.2 _ hj)

lemma outer_exists (hn : good w.1) (hab : Anchor.Span (lo w) (hi w)) (hk : 0 < k)
    (r : Bool) : ∃ i, outer r w i := by
  obtain ⟨p,hp⟩ := extreme_exists hn hab r (dataAt w) hk
  obtain ⟨i,hi,rfl⟩ := win_entry (w := w) hn hp.1
  exact ⟨i,hi,fun j hj => (ahead_iff hp.1.1 (sound hn hj.1).1).mpr
    (hp.2 _ (highest_win hn hj))⟩

end TetrominoDeposition.Sh.Upright.PathProof.Reader
