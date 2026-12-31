/-
Le Chen. Proof. One time cell of a fine mesh: a site has no launch, only launches of the
colour that keeps the site, or a launch of the other colour. Paths across the cell against
steps of the finite graph. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Repeat.Exposed
public import TetrominoDeposition.Shells.Repeat.Terminal
public import TetrominoDeposition.Shells.Diameter.SpliceStay
public import TetrominoDeposition.Shells.CuttingPlanarity.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Repeat

open Cell (AxisZ)
open Variables (cut_endpoints join_endpoints cost_join stay)
open CuttingPlanarity (cutting)
open Diameter (splice_required splice_instant_eq splice_before_lt_after)

/-- State 0: no launch. State 1: only the colour that keeps the site. State 2:
a launch of the colour that allows a unit move. -/
def Ok (t : Fin 3) (y z : ℤ) : Prop := z = y ∨ (t = 2 ∧ |z-y| ≤ 1)

open Classical in
def charge (c : ℝ) (t : Fin 3) (y z : ℤ) : ℝ := c - if z = y ∧ t ≠ 0 then 1 else 0

def cells (J : Finset ℤ) (c : ℝ) : Graph ↥J (Fin 3) where
  ok t y z := Ok t y z
  w t y z := charge c t y z
  keep := by
    rintro s t i j h (h1 | ⟨h1, h2⟩)
    · exact .inl h1
    · exact .inr ⟨by omega, h2⟩
  less := by
    intro s t i j h _
    unfold charge
    by_cases h1 : (j:ℤ) = i ∧ s ≠ 0
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
    · rw [ite_eq_right h1]
      split <;> linarith

/-- The state t is the one read from the clocks at y on the open interval. -/
def Reads (X : AxisZ) (l r : ℝ) (y : ℤ) (t : Fin 3) : Prop :=
  (t ≠ 0 ↔ ∃ u ∈ Ioo l r, ∃ e, Launch X u (y,e)) ∧ (t = 2 ↔ ∃ u ∈ Ioo l r, Launch X u (y,true))

/-- All launches at sites of J in the open interval have one common time. -/
def Sparse (X : AxisZ) (l r : ℝ) (J : Set ℤ) : Prop :=
  ∀ u ∈ Ioo l r, ∀ u' ∈ Ioo l r, ∀ z z' : Cell.Tag, z.1 ∈ J → z'.1 ∈ J →
    Launch X u z → Launch X u' z' → u = u'

variable {X : AxisZ} {l r u v c : ℝ} {y z : ℤ} {e : Bool} {t : Fin 3} {J : Set ℤ} {p : History}

lemma reader_moves {m : ℤ} : m ∈ Graphical.readers (Cell.cell e) ↔ m = 0 ∨ (e = true ∧ |m| ≤ 1) := by
  rw [(Cell.cell_data e).2.1]
  cases e
  · simp
  · have : |m| ≤ 1 ↔ m = -1 ∨ m = 0 ∨ m = 1 := by rw [abs_le]; omega
    simp [this]; tauto

/-- The path that takes one given launch with a given allowed move. -/
lemma launch_step (hX : RegularAxis X) (hu : Launch X u (y,e)) {m : ℤ}
    (hm : m ∈ Graphical.readers (Cell.cell e)) :
    ∃ p, Endpoints X none (before u) (after u) y (y+m) p ∧
      p.cost v = -(if m = 0 then 1 else 0) := by
  let q : History := ⟨before u, after u, y, [⟨after u, some (y,e), m⟩]⟩
  have s0 : q.site (before u) = y := by
    simp [q, History.site, History.word, (splice_before_lt_after u).not_ge, Cell.tracedSites]
  have s1 : q.site (after u) = y+m := by
    simp [q, History.site, History.word, Cell.tracedSites]
  refine ⟨q, ⟨⟨⟨.inl rfl, .inr (.inl rfl), (splice_before_lt_after u).le, ?_, ?_, ?_⟩, rfl, rfl⟩,
    rfl, s1⟩, ?_⟩
  · simp [q]
  · intro d hd
    simp only [q, List.mem_singleton] at hd
    subst d
    refine ⟨hm, le_rfl, before u, le_rfl, splice_required.mpr ?_⟩
    rw [s0]
    exact ⟨u, e, hu, rfl, rfl, rfl⟩
  · intro a b tag ha hb hr
    obtain ⟨s, f, hs, rfl, rfl, rfl⟩ := splice_required.mp hr
    have hst := splice_instant_eq (t := u) ha hb
    subst s
    rw [s0] at hs ⊢
    have hh := (CuttingPlanarity.launch_unique hX hu hs).2
    exact ⟨_, List.mem_cons_self, rfl, congrArg (fun e => some (y,e)) hh⟩
  · have h1 : q.duration = 0 := by
      change u - u = 0; ring
    have h2 : q.reward = if m = 0 then 1 else 0 := by
      simp [q, History.reward, Decision.reward, (Cell.cell_data e).2.2 m hm]
    rw [History.cost, h1, h2]
    push_cast; ring

/-- A step of the graph is a path across the cell that costs no more. -/
lemma step_up (hX : RegularAxis X) (hl : l < r) (ht : Reads X l r y t)
    (hz : Ok t y z) :
    ∃ p, Endpoints X none (before l) (before r) y z p ∧ p.cost v ≤ charge (v*(r-l)) t y z := by
  -- take the launch at u and wait otherwise
  have go : ∀ u ∈ Ioo l r, ∀ e, Launch X u (y,e) → (z-y) ∈ Graphical.readers (Cell.cell e) →
      ∃ p, Endpoints X none (before l) (before r) y z p ∧
        p.cost v ≤ v*(r-l) - (if z - y = 0 then 1 else 0) := by
    intro u hu e hle hm
    obtain ⟨p₁, h₁, c₁⟩ := stay hX (a := before l) (b := before u) (.inl rfl) (.inl rfl)
      (before_mono hu.1.le) y v
    obtain ⟨p₂, h₂, c₂⟩ := launch_step (v := v) hX hle hm
    have e0 : y + (z-y) = z := by ring
    rw [e0] at h₂
    obtain ⟨p₃, h₃, c₃⟩ := stay hX (a := after u) (b := before r) (.inr (.inl rfl)) (.inl rfl)
      (Prod.Lex.le_iff.2 (.inl hu.2)) z v
    have h₄ := join_endpoints (cutting X) h₁ h₂
    refine ⟨_, join_endpoints (cutting X) h₄ h₃, ?_⟩
    rw [cost_join v (h₄.1.2.2.trans h₃.1.2.1.symm), cost_join v (h₁.1.2.2.trans h₂.1.2.1.symm), c₂]
    change p₁.cost v ≤ v*(u-l) at c₁
    change p₃.cost v ≤ v*(r-u) at c₃
    linarith
  by_cases h0 : z = y
  · subst z
    by_cases h1 : t = 0
    · obtain ⟨p, h, hc⟩ := stay hX (a := before l) (b := before r) (.inl rfl) (.inl rfl)
        (before_mono hl.le) y v
      refine ⟨p, h, hc.trans (le_of_eq ?_)⟩
      rw [charge, ite_eq_right (by simp [h1])]
      change v*(r-l) = _; ring
    · obtain ⟨u, hu, e, he⟩ := ht.1.1 h1
      obtain ⟨p, h, hc⟩ := go u hu e he (reader_moves.2 (.inl (sub_self y)))
      refine ⟨p, h, hc.trans (le_of_eq ?_)⟩
      simp [charge, h1]
  · obtain ⟨h1, h2⟩ := hz.resolve_left h0
    obtain ⟨u, hu, he⟩ := ht.2.1 h1
    obtain ⟨p, h, hc⟩ := go u hu true he (reader_moves.2 (.inr ⟨rfl, h2⟩))
    refine ⟨p, h, hc.trans (le_of_eq ?_)⟩
    simp [charge, h0, sub_ne_zero.2 h0]

/-- A path across a cell with one launch time is a step of the graph, and the
step costs no more. -/
lemma step_down (hq : ∀ z, ¬ Launch X l z) (hs : Sparse X l r J)
    (ht : Reads X l r y t) (hp : Endpoints X none (before l) (before r) y z p)
    (hJ : p.Confined none J) : Ok t y z ∧ charge (v*(r-l)) t y z ≤ p.cost v := by
  obtain ⟨⟨hv, hf, hl⟩, hy, hz⟩ := hp
  have hd : p.duration = r-l := by rw [History.duration, hf, hl]; rfl
  have act : ∀ d ∈ p.steps, ∃ u e, u ∈ Ioo l r ∧ d.post = after u ∧ d.tag = some (p.site (before u),e) ∧
      p.site (before u) ∈ J ∧ Launch X u (p.site (before u),e) := by
    intro d hd
    obtain ⟨-, hb, a, ha, hr⟩ := hv.2.2.2.2.1 d hd
    obtain ⟨u, e, hu, rfl, hpost, htag⟩ := splice_required.mp hr
    have h1 : l ≤ u := time_mono (hf.symm.trans_le ha)
    have h2 : after u ≤ before r := hpost.symm.trans_le (hb.trans_eq hl)
    have h3 : u < r := by
      rcases Prod.Lex.le_iff.1 h2 with h | h
      · exact h
      · exact absurd (show (2 : Fin 3) ≤ 0 from h.2) (by decide)
    have h4 : l ≠ u := fun h => hq _ (h ▸ hu)
    exact ⟨u, e, ⟨lt_of_le_of_ne h1 h4, h3⟩, hpost, htag,
      hJ _ ⟨.inl rfl, ha, (splice_before_lt_after u).le.trans (hpost.symm.trans_le hb)⟩, hu⟩
  cases he : p.steps with
  | nil =>
    have h1 : z = y := by
      rw [← hz, ← hy]; simp [History.finish, History.site, History.word, he, Cell.tracedSites]
    have h2 : p.cost v = v*(r-l) := by
      rw [History.cost, hd]; simp [History.reward, he]
    refine ⟨.inl h1, ?_⟩
    rw [h2, charge]
    split <;> linarith
  | cons d ds =>
    obtain ⟨u, e, hu, hpost, htag, hsJ, hlaunch⟩ := act d (by rw [he]; exact List.mem_cons_self)
    cases ds with
    | cons f fs =>
      obtain ⟨u', e', hu', hpost', -, hsJ', hlaunch'⟩ := act f (by rw [he]; simp)
      have h1 := hs u hu u' hu' _ _ hsJ hsJ' hlaunch hlaunch'
      have h2 := hv.2.2.2.1
      rw [he] at h2
      have h3 := (List.pairwise_cons.1 h2).1 f List.mem_cons_self
      rw [hpost, hpost', h1] at h3
      exact (lt_irrefl _ h3).elim
    | nil =>
      have h1 : before u < d.post := (splice_before_lt_after u).trans_eq hpost.symm
      have h2 : p.site (before u) = y := by
        rw [← hy]; simp [History.site, History.word, he, h1.not_ge, Cell.tracedSites]
      have hb := (hv.2.2.2.2.1 d (by rw [he]; exact List.mem_cons_self)).2.1
      have h3 : z = y + d.move := by
        rw [← hz, ← hy]
        simp [History.finish, History.site, History.word, he, hb, Cell.tracedSites]
      have ha := (hv.2.2.2.2.1 d (by rw [he]; exact List.mem_cons_self)).1
      simp only [Decision.Allowed, htag] at ha
      rw [h2] at hlaunch
      have h4 : p.cost v = v*(r-l) - (if d.move = 0 then 1 else 0) := by
        rw [History.cost, hd]
        simp only [History.reward, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, Decision.reward, htag, (Cell.cell_data e).2.2 _ ha]
        push_cast; ring
      have h5 : t ≠ 0 := ht.1.2 ⟨u, hu, e, hlaunch⟩
      rw [h4, charge]
      rcases reader_moves.1 ha with h6 | ⟨rfl, h6⟩
      · have h7 : z = y := by rw [h3, h6, add_zero]
        refine ⟨.inl h7, ?_⟩
        rw [ite_eq_left ⟨h7, h5⟩, ite_eq_left h6]
      · refine ⟨.inr ⟨ht.2.2 ⟨u, hu, hlaunch⟩, by rw [h3]; simpa using h6⟩, ?_⟩
        by_cases h7 : d.move = 0
        · rw [ite_eq_left ⟨by rw [h3, h7, add_zero], h5⟩, ite_eq_left h7]
        · rw [ite_eq_right h7]
          split <;> linarith

end TetrominoDeposition.Shells.Repeat
