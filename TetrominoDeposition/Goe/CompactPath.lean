/-
Le Chen. T:goe-flat, L:goe-compact, step 2, the paths: the least cost of a pair in the box, and the
replacement of both ends of an optimal path. One realization, no probability. Book, Chapter 18
(E:goe-box-bound and E:goe-compact-4).
-/
module

public import TetrominoDeposition.Goe.CompactTarget
import TetrominoDeposition.Shells.Variables.PathCost
import TetrominoDeposition.Shells.Variables.PathMatch
import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables

variable {X : AxisZ} {S : Scales} {c : ℝ} {i j : ℤ}

/-- A least cost path between two prescribed ends. -/
def Optimal (X : AxisZ) (c s t : ℝ) (i j : ℤ) (p : History) : Prop :=
  Endpoints X none (before (-t)) (before (-s)) j i p ∧
    ∀ q, Endpoints X none (before (-t)) (before (-s)) j i q → p.cost c ≤ q.cost c

lemma cost_of_ends {s t : ℝ} {p : History}
    (h : Endpoints X none (before (-t)) (before (-s)) j i p) :
    p.cost c = c * (t - s) - p.reward := by
  obtain ⟨⟨-, h1, h2⟩, -⟩ := h
  rw [History.cost, History.duration, h1, h2, time_before, time_before]
  ring

/-- The reward of an optimal path is the greatest one. -/
lemma Optimal.greatest {s t : ℝ} {p : History} (h : Optimal X c s t i j p) :
    IsGreatest (cutRewards X s t i j) (p.reward : ℝ) := by
  refine ⟨⟨p, h.1, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have := h.2 q hq
  rw [cost_of_ends h.1, cost_of_ends hq] at this
  show (q.reward : ℝ) ≤ p.reward
  linarith

lemma Optimal.value {s t : ℝ} {p : History} (h : Optimal X c s t i j p) :
    cutReward X s t i j = p.reward := h.greatest.csSup_eq

/-- F_n is minus the least cost, divided by n^(1/3). -/
lemma Optimal.rescaled {n s t : ℝ} {p : History} (h : Optimal X c (n * s) (n * t) i j p) :
    rescaledReward X c n s t i j = -p.cost c / n ^ (1 / 3 : ℝ) := by
  rw [rescaledReward, h.value, cost_of_ends h.1]
  congr 1
  ring

/-- The joins that the upper cost supplies: between any two sites at distance at most r, one of
them within R of zero, over any duration in [a,3a] inside the slab. -/
def Joins (X : AxisZ) (c lo hi a r R G : ℝ) : Prop :=
  ∀ (s t : ℝ) (i j : ℤ), lo ≤ s → t ≤ hi → a ≤ t - s → t - s ≤ 3 * a →
    |(i : ℝ) - j| ≤ r → (|(i : ℝ)| ≤ R ∨ |(j : ℝ)| ≤ R) →
    ∃ p, Endpoints X none (before (-t)) (before (-s)) j i p ∧ p.cost c ≤ G

/-- Replace both ends of an optimal path. The middle piece is kept. -/
lemma replace_ends (hc : Cutting X) {lo hi a r R G Λ s t s' t' : ℝ} {i' j' : ℤ} {p : History}
    (ha : 0 < a) (hj : Joins X c lo hi a (Λ * S.W (2 * a) + r) R G)
    (hp : Optimal X c s t i j p) (hr : Diameter.RangeCost S c a Λ p)
    (hst : 4 * a ≤ t - s) (hs : |s - s'| ≤ a) (ht : |t - t'| ≤ a) (h1 : lo ≤ s') (h2 : t' ≤ hi)
    (hi' : |(i : ℝ) - i'| ≤ r) (hj' : |(j : ℝ) - j'| ≤ r) (hiR : |(i' : ℝ)| ≤ R)
    (hjR : |(j' : ℝ)| ≤ R) :
    ∃ q, Endpoints X none (before (-t')) (before (-s')) j' i' q ∧
      q.cost c ≤ p.cost c + 2 * (Λ * S.B (2 * a)) + 2 * G := by
  obtain ⟨⟨⟨hv, hf, hl⟩, hstart, hfin⟩, -⟩ := hp
  rw [abs_le] at hs ht
  have b0 (r : ℝ) : IsLayer none (before r) := .inl rfl
  have le {r r' : ℝ} (h : r ≤ r') : before r ≤ before r' :=
    Intervals.before_le (by rwa [time_before])
  have o1 : p.On none p.first := on_first hv
  have o2 : p.On none p.last := on_last hv
  have m1 : p.On none (before (-t + 2 * a)) :=
    ⟨b0 _, by rw [hf]; exact le (by linarith), by rw [hl]; exact le (by linarith)⟩
  have m2 : p.On none (before (-s - 2 * a)) :=
    ⟨b0 _, by rw [hf]; exact le (by linarith), by rw [hl]; exact le (by linarith)⟩
  have m12 : before (-t + 2 * a) ≤ before (-s - 2 * a) := le (by linarith)
  have d1 : time (before (-t + 2 * a)) - time p.first = 2 * a := by
    rw [hf, time_before, time_before]; ring
  have d2 : time p.last - time (before (-s - 2 * a)) = 2 * a := by
    rw [hl, time_before, time_before]; ring
  obtain ⟨c1, r1⟩ := hr _ _ o1 m1 m1.2.1 (by rw [d1]; linarith)
  obtain ⟨c2, r2⟩ := hr _ _ m2 o2 m2.2.2 (by rw [d2]; linarith)
  rw [d1] at c1 r1
  rw [d2] at c2 r2
  have s1 := r1 _ _ m1 o1 ⟨m1.2.1, le_rfl⟩ ⟨le_rfl, m1.2.1⟩
  have s2 := r2 _ _ m2 o2 ⟨le_rfl, m2.2.2⟩ ⟨m2.2.2, le_rfl⟩
  rw [at_first hv, hstart] at s1
  rw [show p.site p.last = i from hfin] at s2
  obtain ⟨q1, e1, k1⟩ := hj (t - 2 * a) t' (p.site (before (-t + 2 * a))) j' (by linarith) h2
    (by linarith) (by linarith)
    ((abs_sub_le _ (j : ℝ) _).trans (add_le_add s1 hj')) (.inr hjR)
  obtain ⟨q2, e2, k2⟩ := hj s' (s + 2 * a) i' (p.site (before (-s - 2 * a))) h1 (by linarith)
    (by linarith) (by linarith)
    (by
      rw [abs_sub_comm]
      exact (abs_sub_le _ (i : ℝ) _).trans (add_le_add s2 hi')) (.inl hiR)
  rw [show -(t - 2 * a) = -t + 2 * a by ring] at e1
  rw [show -(s + 2 * a) = -s - 2 * a by ring] at e2
  have mid := cut_endpoints hc hv m1 m2 m12
  have a1 := join_endpoints hc e1 mid
  have a2 := join_endpoints hc a1 e2
  refine ⟨_, a2, ?_⟩
  rw [cost_join c (by rw [a1.1.2.2, e2.1.2.1]), cost_join c (by rw [e1.1.2.2, mid.1.2.1]),
    cost_split hc hv m1 c, cut_cost hc hv m1 m2 o2 m12 m2.2.2 c]
  have := (abs_le.1 c1).1
  have := (abs_le.1 c2).1
  linarith

end TetrominoDeposition.Goe
