/-
Le Chen. Proof. The largest subcost of concatenated paths is at most the sum of their
largest subcosts. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.RepeatTarget
public import TetrominoDeposition.Shells.Variables.PathCost
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Repeat

open Cell (AxisZ)
open Variables (cut_cut cut_cost)

variable {X : AxisZ} {p q : History} {a b c : Layer} {x y z : ℤ} {v r t : ℝ}

lemma peak_mono (h : PeakAtMost v r p) (hr : r ≤ t) : PeakAtMost v t p :=
  ⟨h.1.trans hr, fun a b ha hb hab => (h.2 a b ha hb hab).trans hr⟩

lemma peak_cut (hc : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (h : PeakAtMost v r p) : PeakAtMost v r (p.restrict a b) := by
  refine ⟨h.1, fun c d hc' hd hcd => ?_⟩
  rw [cut_cut hc hp ha hb hc'.2.1 hcd hd.2.2]
  exact h.2 c d ⟨hc'.1, ha.2.1.trans hc'.2.1, hc'.2.2.trans hb.2.2⟩
    ⟨hd.1, ha.2.1.trans hd.2.1, hd.2.2.trans hb.2.2⟩ hcd

/-- Both parts of a concatenation, read inside it. -/
lemma join_pieces (hc : Cutting X) (hp : Endpoints X none a b x y p)
    (hq : Endpoints X none b c y z q) :
    (p.join q).Valid X none ∧ (p.join q).first = a ∧ (p.join q).last = c ∧
    a ≤ b ∧ b ≤ c ∧ IsLayer none a ∧ IsLayer none b ∧ IsLayer none c ∧
    (p.join q).restrict b c = q ∧
    (∀ s u, a ≤ s → s ≤ u → u ≤ b → (p.join q).restrict s u = p.restrict s u) ∧
    ∀ s u, b ≤ s → s ≤ u → u ≤ c → (p.join q).restrict s u = q.restrict s u := by
  rcases hp with ⟨⟨hp, rfl, rfl⟩, rfl, rfl⟩
  rcases hq with ⟨⟨hq, hm, rfl⟩, hs, rfl⟩
  obtain ⟨⟨hj, -, -⟩, -, e₁, e₂⟩ := hc.2.2 p q none hp hq hm.symm hs.symm
  have hb : p.last ≤ q.last := hm.ge.trans hq.2.2.1
  have f0 : (p.join q).On none p.first := ⟨hp.1, le_rfl, hj.2.2.1⟩
  have fm : (p.join q).On none p.last := ⟨hp.2.1, hp.2.2.1, hb⟩
  have f1 : (p.join q).On none q.last := ⟨hq.2.1, hj.2.2.1, le_rfl⟩
  rw [hm] at e₂
  refine ⟨hj, rfl, rfl, hp.2.2.1, hb, hp.1, hp.2.1, hq.2.1, e₂, ?_, ?_⟩
  · intro s u h1 h2 h3
    rw [← cut_cut hc hj f0 fm h1 h2 h3, e₁]
  · intro s u h1 h2 h3
    rw [← cut_cut hc hj fm f1 h1 h2 h3, e₂]

theorem peak_join (hc : Cutting X) (hp : Endpoints X none a b x y p)
    (hq : Endpoints X none b c y z q) (h₁ : PeakAtMost v r p) (h₂ : PeakAtMost v t q) :
    PeakAtMost v (r+t) (p.join q) := by
  obtain ⟨hj, hf, hl, hab, hbc, la, lb, lc, -, left, right⟩ := join_pieces hc hp hq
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
  rw [cut_cost hc hj hs ⟨lb, hf.trans_le hab, hbc.trans_eq hl.symm⟩ hu h4 h3 v,
    left s b has h4 le_rfl, right b u le_rfl h3 huc]
  exact add_le_add (h₁.2 s b (on₁ hs.1 has h4) (on₁ lb hab le_rfl) h4)
    (h₂.2 b u (on₂ lb le_rfl hbc) (on₂ hu.1 h3 huc) h3)

/-- Replace the last piece by one that costs at most g more and whose subcosts
are at least -e. No subcost exceeds the old maximum by more than g+2e. -/
theorem peak_replace {q' : History} {z' : ℤ} {g e : ℝ} (hc : Cutting X)
    (hp : Endpoints X none a b x y p) (hq : Endpoints X none b c y z q)
    (hq' : Endpoints X none b c y z' q') (he : 0 ≤ e) (hg : 0 ≤ g)
    (h : PeakAtMost v r (p.join q)) (hcost : q'.cost v ≤ q.cost v + g)
    (low : ∀ s u, q'.On none s → q'.On none u → s ≤ u → -e ≤ (q'.restrict s u).cost v) :
    PeakAtMost v (r+g+2*e) (p.join q') := by
  obtain ⟨hj, hf, hl, hab, hbc, la, lb, lc, eq, left, right⟩ := join_pieces hc hp hq
  obtain ⟨hj', hf', hl', -, -, -, -, -, eq', left', right'⟩ := join_pieces hc hp hq'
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
  have tail : ((p.join q').restrict s c).cost v ≤ r + g + e := by
    rcases le_total s b with h4 | h4
    · have h5 := cut_cost hc hj' hs (on' lb hab hbc) (on' lc (hab.trans hbc) le_rfl) h4 hbc v
      have h6 := cut_cost hc hj (on hs.1 has (hsu.trans huc)) (on lb hab hbc)
        (on lc (hab.trans hbc) le_rfl) h4 hbc v
      have h7 := h.2 s c (on hs.1 has (hsu.trans huc)) (on lc (hab.trans hbc) le_rfl)
        (h4.trans hbc)
      rw [eq', left' s b has h4 le_rfl] at h5
      rw [eq, left s b has h4 le_rfl] at h6
      linarith
    · have h5 := cut_cost hc hj' (on' lb hab hbc) hs (on' lc (hab.trans hbc) le_rfl) h4
        (hsu.trans huc) v
      have h6 := h.2 b c (on lb hab hbc) (on lc (hab.trans hbc) le_rfl) hbc
      have h7 := low b s (on₂ lb le_rfl hbc) (on₂ hs.1 h4 (hsu.trans huc)) h4
      rw [eq', right' b s le_rfl h4 (hsu.trans huc)] at h5
      rw [eq] at h6
      linarith
  have h5 := cut_cost hc hj' hs hu (on' lc (hab.trans hbc) le_rfl) hsu huc v
  have h6 := low u c (on₂ hu.1 h3 huc) (on₂ lc hbc le_rfl) huc
  rw [right' u c h3 huc le_rfl] at h5
  linarith

/-- With subcosts at least -e, the largest subcost is at most the cost plus 2e. -/
theorem peak_of_cost {e : ℝ} (hc : Cutting X) (hp : p.Valid X none) (he : 0 ≤ e)
    (hr : 0 ≤ r) (hcost : p.cost v ≤ r)
    (low : ∀ s u, p.On none s → p.On none u → s ≤ u → -e ≤ (p.restrict s u).cost v) :
    PeakAtMost v (r+2*e) p := by
  refine ⟨by linarith, fun s u hs hu hsu => ?_⟩
  have h0 : p.On none p.first := ⟨hp.1, le_rfl, hp.2.2.1⟩
  have h1 : p.On none p.last := ⟨hp.2.1, hp.2.2.1, le_rfl⟩
  have h2 := Variables.cost_split hc hp hs v
  have h3 := cut_cost hc hp hs hu h1 hsu hu.2.2 v
  linarith [low _ _ h0 hs hs.2.1, low _ _ hu h1 hu.2.2]

end TetrominoDeposition.Shells.Repeat
