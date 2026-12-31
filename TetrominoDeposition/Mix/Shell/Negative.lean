/-
Le Chen. L:mix-shell, the dictionary on the negative side of the axis: the paths of a field
between two layers at the ages f > r ≥ 0 are the pieces of the cost bounds over one window
between r and f, with the same ends and the same number of launches. At r = 0 no launch at
time 0 is used, which holds in every shell (`ageClear`). Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.LateEnds
import TetrominoDeposition.Ring.DyadicBox.Closure
import TetrominoDeposition.Shells.Diameter.SpliceCut
import TetrominoDeposition.Shells.Diameter.SpliceStay
import TetrominoDeposition.Shells.Variables.PathCost
import TetrominoDeposition.Shells.Variables.Stay

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Graphical (Counts Time good)
open Cell (AxisZ Bits storeField fieldOf stored)
open Shells (History Layer Endpoints Launch RegularAxis Cutting IsLayer time)
open Ring.Confined (traceLine)

variable {n : Counts} {b : Bits} {Y : AxisZ} {s t : Time} {x y q : ℤ} {w : Set Time} {a c : Layer}

/-- The window w holds exactly the launches read between the layers a and c. -/
def Shows (n : Counts) (b : Bits) (Y : AxisZ) (a c : Layer) (s : Time) (w : Set Time) : Prop :=
  ∀ x y q, (∃ p, Endpoints Y none a c x y p ∧ p.reward = q) ↔
    ∃ V, Ring.Box.segment n b s w x y q V

lemma segment_late (hw : w ⊆ Ioi s) :
    (∃ V, Ring.Box.segment n b s w x y q V) ↔ ∃ V, traceLine n b s w x y q V := by
  have e1 : w ∩ Ioi s = w := inter_eq_left.2 hw
  have e2 : w ∩ {s} = ∅ := by
    ext r
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    rintro h rfl
    exact lt_irrefl _ (hw h)
  have none (z y p : ℤ) (W : Set ℤ) :
      traceLine n b s (∅ : Set Time) z y p W ↔ y = z ∧ p = 0 ∧ W = {z} :=
    Ring.Confined.route_empty fun _ h => h.elim
  unfold Ring.Box.segment
  simp only [e1, e2, none]
  constructor
  · rintro ⟨V, z, r, p, U, W, h, ⟨rfl, rfl, -⟩, rfl, -⟩
    exact ⟨U, by rwa [add_zero]⟩
  · rintro ⟨V, h⟩
    exact ⟨_, y, q, 0, V, {y}, h, ⟨rfl, rfl, rfl⟩, (add_zero q).symm, rfl⟩

/-- If nothing is launched at the time r, the two layers there are the same end for a path. -/
lemma end_quiet (hr : RegularAxis Y) (hc : Cutting Y) {r : ℝ} (hq : ∀ z, ¬ Launch Y r z)
    (hl : a ≤ Shells.before r) :
    (∃ p, Endpoints Y none a (Shells.after r) x y p ∧ p.reward = q) ↔
      ∃ p, Endpoints Y none a (Shells.before r) x y p ∧ p.reward = q := by
  have hm := (Shells.Diameter.splice_before_lt_after r).le
  have hb : IsLayer none (Shells.before r) := .inl rfl
  have still {z v : ℤ} {p : History}
      (h : Endpoints Y none (Shells.before r) (Shells.after r) z v p) :
      v = z ∧ p.reward = 0 := by
    obtain ⟨h, rfl, rfl⟩ := h
    exact Shells.Diameter.splice_quiet hq h
  constructor
  · rintro ⟨p, ⟨⟨hp, h1, h2⟩, rfl, rfl⟩, rfl⟩
    have l1 : p.first ≤ Shells.before r := h1 ▸ hl
    have l2 : Shells.before r ≤ p.last := h2 ▸ hm
    obtain ⟨a1, a2, a3⟩ := Shells.Diameter.splice_restrict hc hp hp.1 hb ⟨le_rfl, l1, l2⟩
    obtain ⟨b1, b2, b3⟩ := Shells.Diameter.splice_restrict hc hp hb hp.2.1 ⟨l1, l2, le_rfl⟩
    have k := still (p := p.restrict (Shells.before r) p.last)
      ⟨by rw [← h2]; exact b1, b2, b3⟩
    refine ⟨p.restrict p.first (Shells.before r),
      ⟨by rw [← h1]; exact a1, a2.trans (Shells.Diameter.splice_start hc hp).symm,
        a3.trans k.1.symm⟩, ?_⟩
    rw [Shells.Diameter.splice_reward_cut hc hp ⟨hb, l1, l2⟩, k.2, add_zero]
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨p₀, hp₀, -⟩ := Shells.Variables.stay hr hb (.inr (.inl rfl)) hm y 0
    exact ⟨p.join p₀, Shells.Variables.join_endpoints hc hp hp₀, by
      rw [Shells.Diameter.splice_join_reward, (still hp₀).2, add_zero]⟩

/-- **The dictionary on the negative side.** -/
theorem negative_side (hr : RegularAxis Y) (hc : Cutting Y) (hn : good n)
    (hY : Y.2 = storeField (fieldOf n b)) (hst : s < t) (h0 : s = 0 → ∀ z, ¬ Launch Y 0 z)
    (ha : a = Shells.before (-(t:ℝ)) ∨ a = Shells.after (-(t:ℝ)))
    (hb : c = Shells.before (-(s:ℝ)) ∨ c = Shells.after (-(s:ℝ))) :
    ∃ w, Ioo s t ⊆ w ∧ w ⊆ Icc s t ∧ Shows n b Y a c s w := by
  have hlt : -(t:ℝ) < -(s:ℝ) := neg_lt_neg (NNReal.coe_lt_coe.2 hst)
  have main : ∃ w, Ioo s t ⊆ w ∧ w ⊆ Ioc s t ∧ a ≤ Shells.before (-(s:ℝ)) ∧ IsLayer none a ∧
      ∀ x y q, (∃ p, Endpoints Y none a (Shells.before (-(s:ℝ))) x y p ∧ p.reward = q) ↔
        ∃ V, traceLine n b s w x y q V := by
    rcases ha with rfl | rfl
    · refine ⟨Ioc s t, Ioo_subset_Ioc_self, subset_rfl, Prod.Lex.le_iff.2 (.inl hlt), .inl rfl,
        fun x y q => ⟨?_, fun ⟨V, h⟩ => trace_history hn hY hst.le h⟩⟩
      rintro ⟨p, hp, rfl⟩
      exact history_trace hn hY hst.le hp
    · refine ⟨Ioo s t, subset_rfl, Ioo_subset_Ioc_self, after_lt_before hlt, .inr (.inl rfl),
        fun x y q => ⟨?_, fun ⟨V, h⟩ => after_trace hr hc hn hY hst h⟩⟩
      rintro ⟨p, hp, rfl⟩
      exact trace_after hc hn hY hst hp
  obtain ⟨w, h1, h2, hl, -, H⟩ := main
  have hw : w ⊆ Ioi s := fun r h => (h2 h).1
  have early : Shows n b Y a (Shells.before (-(s:ℝ))) s w :=
    fun x y q => (H x y q).trans (segment_late hw).symm
  rcases hb with rfl | rfl
  · exact ⟨w, h1, h2.trans Ioc_subset_Icc_self, early⟩
  · rcases eq_zero_or_pos s with e | hs
    · refine ⟨w, h1, h2.trans Ioc_subset_Icc_self, fun x y q => ?_⟩
      refine (end_quiet hr hc ?_ hl).trans (early x y q)
      rw [e, NNReal.coe_zero, neg_zero]
      exact h0 e
    · exact ⟨insert s w, h1.trans (subset_insert _ _),
        insert_subset ⟨le_rfl, hst.le⟩ (h2.trans Ioc_subset_Icc_self),
        fun x y q => end_after hr hc hn hY hs hl hw H⟩

end TetrominoDeposition.Mix.Shell
