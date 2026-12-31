/-
Le Chen. T:sh-order, I10f. Concatenation and replacement on a paid path. Book, Chapters
16 and 20. Based on Shells.Repeat.Peak, with bar rewards in book units.
-/
module

public import TetrominoDeposition.Sh.UprightRepeatProofCore
public import TetrominoDeposition.Shells.Variables.PathCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh.Upright.Repetition

open Shells

open Cell (AxisZ)
open Variables (cut_cut)

variable {X : AxisZ} {p q : History} {a b c : Layer} {x y z : ℤ} {v r t : ℝ}

lemma peak_mono (h : BarrierAtMost v r p) (hr : r ≤ t) : BarrierAtMost v t p :=
  ⟨h.1.trans hr, fun a b ha hb hab => (h.2 a b ha hb hab).trans hr⟩

lemma peak_cut (hc : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (h : BarrierAtMost v r p) : BarrierAtMost v r (p.restrict a b) := by
  refine ⟨h.1, fun c d hc' hd hcd => ?_⟩
  rw [cut_cut hc hp ha hb hc'.2.1 hcd hd.2.2]
  exact h.2 c d ⟨hc'.1, ha.2.1.trans hc'.2.1, hc'.2.2.trans hb.2.2⟩
    ⟨hd.1, ha.2.1.trans hd.2.1, hd.2.2.trans hb.2.2⟩ hcd

theorem peak_join (hc : Cutting X) (hp : Endpoints X none a b x y p)
    (hq : Endpoints X none b c y z q) (h₁ : BarrierAtMost v r p) (h₂ : BarrierAtMost v t q) :
    BarrierAtMost v (r+t) (p.join q) := by
  obtain ⟨hj, hf, hl, hab, hbc, la, lb, lc, -, left, right⟩ := Shells.Repeat.join_pieces hc hp hq
  have on₁ {s : Layer} (hs : IsLayer none s) (h : a ≤ s) (h' : s ≤ b) : p.On none s :=
    ⟨hs, hp.1.2.1.trans_le h, h'.trans_eq hp.1.2.2.symm⟩
  have on₂ {s : Layer} (hs : IsLayer none s) (h : b ≤ s) (h' : s ≤ c) : q.On none s :=
    ⟨hs, hq.1.2.1.trans_le h, h'.trans_eq hq.1.2.2.symm⟩
  refine ⟨add_nonneg h₁.1 h₂.1, fun s u hs hu hsu => ?_⟩
  have has : a ≤ s := hf.symm.trans_le hs.2.1
  have huc : u ≤ c := hu.2.2.trans_eq hl
  rcases le_total u b with h3 | h3
  · rw [left s u has hsu h3]
    linarith [h₁.2 s u (on₁ hs.1 has (hsu.trans h3)) (on₁ hu.1 (has.trans hsu) h3) hsu, h₂.1]
  rcases le_total b s with h4 | h4
  · rw [right s u h4 hsu huc]
    linarith [h₂.2 s u (on₂ hs.1 h4 (hsu.trans huc)) (on₂ hu.1 h3 huc) hsu, h₁.1]
  rw [Ordinary.cut_sum additive hc hj hs ⟨lb, hf.trans_le hab, hbc.trans_eq hl.symm⟩ hu h4 h3 v,
    left s b has h4 le_rfl, right b u le_rfl h3 huc]
  exact add_le_add (h₁.2 s b (on₁ hs.1 has h4) (on₁ lb hab le_rfl) h4)
    (h₂.2 b u (on₂ lb le_rfl hbc) (on₂ hu.1 h3 huc) h3)

/-- Replace the last piece by one that costs at most g more and whose subcosts
are at least -e. No subcost exceeds the old maximum by more than g+2e. -/
theorem peak_replace {q' : History} {z' : ℤ} {g e : ℝ} (hc : Cutting X)
    (hp : Endpoints X none a b x y p) (hq : Endpoints X none b c y z q)
    (hq' : Endpoints X none b c y z' q') (he : 0 ≤ e) (hg : 0 ≤ g)
    (h : BarrierAtMost v r (p.join q)) (hcost : cost v q' ≤ cost v q + g)
    (low : ∀ s u, q'.On none s → q'.On none u → s ≤ u → -e ≤ cost v (q'.restrict s u)) :
    BarrierAtMost v (r+g+2*e) (p.join q') := by
  obtain ⟨hj, hf, hl, hab, hbc, la, lb, lc, eq, left, right⟩ := Shells.Repeat.join_pieces hc hp hq
  obtain ⟨hj', hf', hl', -, -, -, -, -, eq', left', right'⟩ := Shells.Repeat.join_pieces hc hp hq'
  have on {s : Layer} (hs : IsLayer none s) (h : a ≤ s) (h' : s ≤ c) : (p.join q).On none s :=
    ⟨hs, hf.trans_le h, h'.trans_eq hl.symm⟩
  have on' {s : Layer} (hs : IsLayer none s) (h : a ≤ s) (h' : s ≤ c) :
      (p.join q').On none s :=
    ⟨hs, hf'.trans_le h, h'.trans_eq hl'.symm⟩
  have on₂ {s : Layer} (hs : IsLayer none s) (h : b ≤ s) (h' : s ≤ c) : q'.On none s :=
    ⟨hs, hq'.1.2.1.trans_le h, h'.trans_eq hq'.1.2.2.symm⟩
  refine ⟨by linarith [h.1], fun s u hs hu hsu => ?_⟩
  have has : a ≤ s := hf'.symm.trans_le hs.2.1
  have huc : u ≤ c := hu.2.2.trans_eq hl'
  rcases le_total u b with h3 | h3
  · rw [left' s u has hsu h3, ← left s u has hsu h3]
    linarith [h.2 s u (on hs.1 has (hsu.trans huc)) (on hu.1 (has.trans hsu) huc) hsu]
  -- the cost from s to the end
  have tail : cost v ((p.join q').restrict s c) ≤ r + g + e := by
    rcases le_total s b with h4 | h4
    · have h5 := Ordinary.cut_sum additive hc hj' hs (on' lb hab hbc) (on' lc (hab.trans hbc) le_rfl) h4 hbc v
      have h6 := Ordinary.cut_sum additive hc hj (on hs.1 has (hsu.trans huc)) (on lb hab hbc)
        (on lc (hab.trans hbc) le_rfl) h4 hbc v
      have h7 := h.2 s c (on hs.1 has (hsu.trans huc)) (on lc (hab.trans hbc) le_rfl)
        (h4.trans hbc)
      rw [eq', left' s b has h4 le_rfl] at h5
      rw [eq, left s b has h4 le_rfl] at h6
      linarith
    · have h5 := Ordinary.cut_sum additive hc hj' (on' lb hab hbc) hs (on' lc (hab.trans hbc) le_rfl) h4
        (hsu.trans huc) v
      have h6 := h.2 b c (on lb hab hbc) (on lc (hab.trans hbc) le_rfl) hbc
      have h7 := low b s (on₂ lb le_rfl hbc) (on₂ hs.1 h4 (hsu.trans huc)) h4
      rw [eq', right' b s le_rfl h4 (hsu.trans huc)] at h5
      rw [eq] at h6
      linarith
  have h5 := Ordinary.cut_sum additive hc hj' hs hu (on' lc (hab.trans hbc) le_rfl) hsu huc v
  have h6 := low u c (on₂ hu.1 h3 huc) (on₂ lc hbc le_rfl) huc
  rw [right' u c h3 huc le_rfl] at h5
  linarith

/-- With subcosts at least -e, the largest subcost is at most the cost plus 2e. -/
theorem peak_of_cost {e : ℝ} (hc : Cutting X) (hp : p.Valid X none) (he : 0 ≤ e)
    (hr : 0 ≤ r) (hcost : cost v p ≤ r)
    (low : ∀ s u, p.On none s → p.On none u → s ≤ u → -e ≤ cost v (p.restrict s u)) :
    BarrierAtMost v (r+2*e) p := by
  refine ⟨by linarith, fun s u hs hu hsu => ?_⟩
  have h0 : p.On none p.first := ⟨hp.1, le_rfl, hp.2.2.1⟩
  have h1 : p.On none p.last := ⟨hp.2.1, hp.2.2.1, le_rfl⟩
  have h2 := Ordinary.split_cost additive hc hp hs v
  have h3 := Ordinary.cut_sum additive hc hp hs hu h1 hsu hu.2.2 v
  linarith [low _ _ h0 hs hs.2.1, low _ _ hu h1 hu.2.2]

end TetrominoDeposition.Sh.Upright.Repetition
