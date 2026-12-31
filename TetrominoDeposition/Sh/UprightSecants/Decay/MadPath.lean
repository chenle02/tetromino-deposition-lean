/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d part (a). The flat score at slope zero is the
height at the anchor. It starts at zero, does not decrease, and changes only at rings of the
anchor. Book, Chapter 20 (finite search). Uses Sh.incoming, Sh.run_max, Sh.split_moves,
Sh.best_self and Graphical.flow_evolves. Adapted from Sh/Decay/MadPath.lean for the upright
bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.Scores
public import TetrominoDeposition.Sh.Cut
public import TetrominoDeposition.Sh.UprightGrowthTarget
public import TetrominoDeposition.Cell.Rule
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set Topology

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical Cell

/-- The height at the anchor 0 at time t, from the flat profile at time 0. -/
def height (n : Counts) (t : Time) : ℝ := run (3/4) n full 0 (fun x : ℤ => (0:ℝ) * x) t 0

variable {n : Counts}

lemma anchor_height {Ω : Type*} {N : Ω → Counts} {ω : Ω} (hn : good (N ω)) (t : Time) :
    Upright.field N t 0 0 ω = height (N ω) t := by
  have h := incoming (ρ := 3/4) hn full 0 (initialWindow t) 0
  rw [zero_mul, sub_zero] at h
  exact h.symm

lemma height_solution (hn : good n) :
    Solution (step (3/4)) n (marks full) 0 (fun x : ℤ => (0:ℝ) * x)
      (run (3/4) n full 0 (fun x : ℤ => (0:ℝ) * x)) :=
  ((flow_evolves (reads_step (3/4)) hn (marks full)).1 0 _).1

lemma height_zero (hn : good n) : height n 0 = 0 := by
  unfold height
  rw [(height_solution hn).1 0 le_rfl]
  simp

/-- Between rings of the anchor the height is constant. -/
lemma height_const (hn : good n) {r t : Time} (hrt : r ≤ t)
    (hno : ∀ u ∈ Ioc r t, ¬ ring n 0 u) : height n r = height n t := by
  refine (height_solution hn).2.2.1 0 r t (zero_le : (0:Time) ≤ r) hrt fun u hu hc => ?_
  obtain ⟨a, g, hf, hfp⟩ := hc
  have hg : g = cell true := hf.2.symm
  rw [hg, (cell_data true).1, Finset.mem_singleton] at hfp
  have ha : a = 0 := by omega
  exact hno u hu (ha ▸ hf.1)

/-- The height does not decrease: stay at the anchor after a best path. -/
lemma height_mono (hn : good n) {r t : Time} (hrt : r ≤ t) : height n r ≤ height n t := by
  have M1 := run_max (ρ := 3/4) (b := full) (s := 0) (t := r) (y := 0) hn
    (fun x : ℤ => (0:ℝ) * x)
  have M2 := run_max (ρ := 3/4) (b := full) (s := 0) (t := t) (y := 0) hn
    (fun x : ℤ => (0:ℝ) * x)
  obtain ⟨x, v, cs, hm, he⟩ := M1.1
  have hb := best_self (ρ := 3/4) (b := full) (y := 0) (by constructor <;> norm_num) hn hrt
  have hne : best (3/4) n full r t 0 0 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hb
    exact absurd hb (by simp)
  obtain ⟨d, hd, l, hl⟩ := optimal hn hrt hne
  rw [hd] at hb
  have hd0 : 0 ≤ d := WithBot.coe_nonneg.mp hb
  have hj := (split_moves (ρ := 3/4) (n := n) (b := full) (zero_le : (0:Time) ≤ r) hrt).2
    ⟨0, l, cs, v, d, hl, hm, rfl, rfl⟩
  have h2 := M2.2 ⟨x, v + d, l ++ cs, hj, rfl⟩
  unfold height
  rw [he]
  linarith

lemma height_nonneg (hn : good n) (t : Time) : 0 ≤ height n t :=
  (height_zero hn).symm.le.trans (height_mono hn (zero_le : (0:Time) ≤ t))

/-- At a positive time without a ring of the anchor the height is locally constant. -/
lemma height_locally_const (hn : good n) {t : Time} (ht0 : 0 < t) (ht : ¬ ring n 0 t) :
    ∀ᶠ s in 𝓝 t, height n s = height n t := by
  set S : Set Time := {u | u ≤ t + 1 ∧ ring n 0 u}
  have hS : S.Finite := (hn.1 0).2.2.2.1 (t + 1)
  have hU : Sᶜ ∩ Iio (t + 1) ∈ 𝓝 t :=
    Filter.inter_mem (hS.isClosed.isOpen_compl.mem_nhds fun h => ht h.2)
      (Iio_mem_nhds (lt_add_one t))
  obtain ⟨a, b, ⟨hta, htb⟩, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht0⟩ ⟨t + 1, lt_add_one t⟩).mp hU
  have hfree : ∀ u ∈ Ioo a b, ¬ ring n 0 u := fun u hu hr =>
    (hsub hu).1 ⟨(hsub hu).2.le, hr⟩
  filter_upwards [Ioo_mem_nhds hta htb] with s hs
  rcases le_total s t with h | h
  · exact height_const hn h fun u hu => hfree u ⟨hs.1.trans hu.1, hu.2.trans_lt htb⟩
  · exact (height_const hn h fun u hu => hfree u ⟨hta.trans hu.1, hu.2.trans_lt hs.2⟩).symm

lemma height_continuousAt (hn : good n) {t : Time} (ht0 : 0 < t) (ht : ¬ ring n 0 t) :
    ContinuousAt (height n) t :=
  tendsto_const_nhds.congr' ((height_locally_const hn ht0 ht).mono fun _ hs => hs.symm)

end TetrominoDeposition.Sh.UprightSecants.Decay
