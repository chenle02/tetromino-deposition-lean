/-
Le Chen. T:line-variance (c), L:jar-time.
Every finite bad path passes the grid test on every sufficiently fine mesh.
The required mesh may depend on the witness path and the record.
-/
module

public import TetrominoDeposition.EveryJar.FrequentTimeProofGrid
import TetrominoDeposition.Cell.AnchorStay
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal Topology

namespace TetrominoDeposition.EveryJar.FrequentGrid

open Graphical Cell

variable {n : Counts} {b : Marks} {t s d : Time} {w : Set Time} {y : ℤ}
  {l : List (Key × ℤ)} {p : Key}

/-- Separate consecutive decisions and all earlier arrivals at each
decision's own anchor. There is no spacing condition on other rings. -/
def Fits (n : Counts) (t d : Time) : List (Key × ℤ) → Prop
  | [] => True
  | (p,_) :: rest =>
    jarHeadTime n t rest + d < stamp n t p ∧
    (∀ j < p.2, arrival n p.1 t j + d < stamp n t p) ∧ Fits n t d rest

private lemma head_lt (hu : 0 < s) (hp : jarPath n b t y (Ioo 0 s) l) :
    jarHeadTime n t l < s := by
  rcases l with _ | ⟨⟨p, c⟩, l⟩
  · exact hu
  · rw [jarPath] at hp
    exact hp.1.1.2.1.2

private lemma mesh_gap {v u : Time} (hv : v < u) (t : Time) :
    ∀ᶠ m in atTop, v + mesh 0 t m < u :=
  ((tendsto_const_nhds (x := v)).add (mesh_small 0 t)).eventually
    (gt_mem_nhds (by simpa using hv : v + 0 < u))

lemma fits_eventually (hn : regular n) (hp : jarPath n b t y w l) :
    ∀ᶠ m in atTop, Fits n t (mesh 0 t m) l := by
  induction l generalizing y w with
  | nil => exact Eventually.of_forall fun _ => trivial
  | cons pc rest ih =>
    obtain ⟨p, c⟩ := pc
    rw [jarPath] at hp
    have hpos := (stamp_spec hn hp.1.1.1 b).1.1
    have hj : ∀ᶠ m in atTop, ∀ j ∈ Iio p.2, arrival n p.1 t j + mesh 0 t m < stamp n t p :=
      (finite_Iio _).eventually_all.mpr fun _ hj =>
        mesh_gap (arrival_order hn hj hp.1.1.1) t
    filter_upwards [mesh_gap (head_lt hpos hp.2.2) t, hj, ih hp.2.2] with m hgap hfirst htail
    exact ⟨hgap, hfirst, htail⟩

/-- If a decision lies in this cell, its key is the first unused one. -/
private lemma first_key (hn : regular n) (hp : p.2 < n p.1 t)
    (hgap : ∀ j < p.2, arrival n p.1 t j + d < stamp n t p)
    (hs : s < stamp n t p) (hu : stamp n t p ≤ s + d) :
    n p.1 s = p.2 ∧ n p.1 s < n p.1 (s + d) := by
  have hm := (hn p.1).2.1
  have hl := hm.le_leftLim hs
  have hle : leftLim (n p.1) (stamp n t p) = p.2 := (arrival_spec hn hp).2
  refine ⟨(hl.trans_eq hle).antisymm (le_of_not_gt fun h => ?_),
    (hl.trans_lt (arrival_spec hn hp).1.2).trans_le (hm hu)⟩
  have ha := before_arrival hn (h.trans hp) le_rfl
  exact (hgap _ h).not_ge (hu.trans (add_le_add_left ha.le _))

/-- A ring at the output anchor always covers it. Thus a path waiting
through a whole mesh interval forces zero increments at that anchor. -/
private lemma idle_of_wait (hn : regular n) (hp : jarPath n b t y w l)
    (hw : ∀ v ∈ w, v ≤ t) (hsub : Ioc 0 (s + d) ⊆ w)
    (hh : jarHeadTime n t l ≤ s) : resumeAt s (n,b) ∈ idle d y := by
  change n y (s + d) - n y s = 0
  apply Nat.sub_eq_zero_of_le
  apply le_of_not_gt
  intro h
  have hu := before_arrival hn h le_rfl
  have hm := hsub (show arrival n y (s+d) (n y s) ∈ Ioc 0 (s+d) from
    ⟨lt_of_le_of_lt bot_le hu, arrival_horizon _ _ _ _⟩)
  obtain ⟨a, g, ha, hj⟩ := anchor_arrival hn b h
  obtain ⟨q, hq, he, _⟩ := visible_index hn hw hm ha hj
  rcases l with _ | ⟨⟨p, c⟩, rest⟩
  · rw [jarPath] at hp
    exact hp q hq
  · rw [jarPath] at hp
    exact hu.not_ge (he.ge.trans ((hp.1.2 q hq).trans hh))

private lemma wait_budget {x a u : ℝ} (f : Bool)
    (h : x + charge f (((s + d : Time) : ℝ) - u) ≤ a) :
    x + charge f ((s : ℝ) - u) ≤ a - charge f d := by
  cases f <;> simp only [charge, Bool.false_eq_true, ite_false, ite_true, NNReal.coe_add] at * <;>
    linarith

/-- Test invariant. The time from the first remaining decision up to the
current tick is assigned to the incoming flag. A decision cell can only
reduce the total charge, even if the flag changes. -/
lemma grid_of_path (μ : Measure Mark) (hn : regular n) (k : ℕ) (f : Bool) (a : ℝ)
    (hp : jarPath n b t y w l) (hf : Fits n t d l) (hw : ∀ v ∈ w, v ≤ t)
    (hsub : Ioc 0 (tick 0 d k) ⊆ w) (hh : jarHeadTime n t l ≤ tick 0 d k)
    (ha : frequentTime μ n b t l +
      charge f ((tick 0 d k : ℝ) - jarHeadTime n t l) ≤ a) :
    (n,b) ∈ grid μ d k y f a := by
  induction k generalizing y w l f a with
  | zero =>
    rw [tick_zero] at hh ha
    rcases l with _ | ⟨⟨p, c⟩, rest⟩
    · rw [grid, mem_ofPred_eq]
      simpa [frequentTime, jarHeadTime, charge] using ha
    · rw [jarPath] at hp
      exact ((stamp_spec hn hp.1.1.1 b).1.1.not_ge hh).elim
  | succ k ih =>
    rw [tick_succ] at hsub hh ha
    rw [grid]
    let s := tick 0 d k
    by_cases hwait : jarHeadTime n t l ≤ s
    · refine Or.inl ⟨ih f _ hp hf hw ?_ hwait (wait_budget f ha),
        idle_of_wait hn hp hw hsub hwait⟩
      exact fun v hv => hsub ⟨hv.1, hv.2.trans le_self_add⟩
    have hlo := lt_of_not_ge hwait
    rcases l with _ | ⟨⟨p, c⟩, rest⟩
    · exact (hwait bot_le).elim
    rw [jarPath] at hp
    rw [Fits] at hf
    rw [jarHeadTime] at hh hlo ha
    obtain ⟨hk, hhit⟩ := first_key hn hp.1.1.1 hf.2.1 hlo hh
    have hd : resumeAt s (n,b) ∈ hit d p.1 := Nat.ne_of_gt (Nat.sub_pos_of_lt hhit)
    have hm : (resumeAt s (n,b)).2 (p.1,0) = b p := by simp [resumeAt, hk]
    have hc : (y - p.1, c) ∈ choices := Finset.mem_product.mpr
      ⟨footprint_range _ _ hp.1.1.2.2, readers_range hp.2.1⟩
    refine Or.inr (mem_biUnion hc ?_)
    dsimp only
    rw [sub_sub_cancel]
    have hrest : jarHeadTime n t rest ≤ s :=
      le_of_add_le_add_right (hf.1.le.trans hh)
    have hw' : ∀ v ∈ Ioo 0 (stamp n t p), v ≤ t :=
      fun _ hv => hv.2.le.trans (hw _ hp.1.1.2.1)
    have hsub' : Ioc 0 s ⊆ Ioo 0 (stamp n t p) :=
      fun _ hv => ⟨hv.1, hv.2.trans_lt hlo⟩
    have hpay : frequentTime μ n b t ((p,c) :: rest) ≤ a := by
      refine le_trans (le_add_of_nonneg_right ?_) ha
      exact ite_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hh)) le_rfl
    rw [frequentTime] at hpay
    by_cases hg : 1 / 8192 ≤ μ.real {b p}
    · refine Or.inl ⟨ih true a hp.2.2 hf.2.2 hw' hsub' hrest ?_, hd⟩
      rw [ite_eq_left hg] at hpay
      change frequentTime μ n b t rest + ((s : ℝ) - jarHeadTime n t rest) ≤ a
      linarith [NNReal.coe_le_coe.mpr hlo.le]
    · refine Or.inr ⟨ih false a hp.2.2 hf.2.2 hw' hsub' hrest ?_, hd, ?_⟩
      · rw [ite_eq_right hg] at hpay
        simpa [charge] using hpay
      · change μ.real {(resumeAt s (n,b)).2 (p.1,0)} < 1 / 8192
        rw [hm]
        exact lt_of_not_ge hg

lemma eventually_grid (μ : Measure Mark) (hn : regular n)
    (hp : jarPath n b t y (Ioc 0 t) l)
    (ha : frequentTime μ n b t l < (t : ℝ) / 384) :
    ∀ᶠ m in atTop, (n,b) ∈ grid μ (mesh 0 t m) m y false ((t : ℝ) / 384) := by
  filter_upwards [fits_eventually hn hp, eventually_gt_atTop 0] with m hf hm
  refine grid_of_path μ hn m false _ hp hf (fun _ hv => hv.2) ?_ ?_ ?_
  · rw [tick_end (show 0 ≤ t from bot_le) hm]
  · rw [tick_end (show 0 ≤ t from bot_le) hm]
    rcases l with _ | ⟨⟨p, c⟩, rest⟩
    · exact bot_le
    · exact arrival_horizon _ _ _ _
  · simpa [charge] using ha.le

end TetrominoDeposition.EveryJar.FrequentGrid
