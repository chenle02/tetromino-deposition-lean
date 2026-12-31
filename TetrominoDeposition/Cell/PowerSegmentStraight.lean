/-
Le Chen. L:power-segment, the straight requirements (Chapter 15) as facts about passages: a
shallow search confines the starts, the flat run supplies one good start, and the runs from
the two tilted lines bound every passage. No probability here.
-/
module

public import TetrominoDeposition.Cell.PowerSegmentMotion
public import TetrominoDeposition.Cell.PowerSegmentCut
public import TetrominoDeposition.Cell.SpatialWords

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Graphical Traced Competition

namespace Traced

variable {n : Counts} {b : Marks} {s t : Time} {z i q : ℤ} {k : ℕ}

/-- A passage is a route. -/
lemma passage_route (hn : good n) (hst : s ≤ t) (hq : passage n b s t z i = (q : WithBot ℤ)) :
    ∃ cs, (cs, z, q) ∈ routes n b s t i := by
  obtain ⟨q', hq', cs, hcs⟩ := optimal_weight hn hst (by rw [hq]; exact WithBot.coe_ne_bot)
  have e : q' = q := by
    have := hq'.symm.trans hq
    exact_mod_cast this
  exact ⟨cs, e ▸ hcs⟩

/-- Requirement (b): when the search from (t, i) on (s, t] is not deeper than
k, every start is within 4 k of i. -/
theorem starts_near (hn : good n) (hst : s ≤ t) (hk : ¬ chain n s k i (Ioc s t))
    (hq : passage n b s t z i = (q : WithBot ℤ)) : |z - i| ≤ 4 * (k:ℤ) := by
  by_contra hz
  obtain ⟨cs, hcs⟩ := passage_route hn hst hq
  let f : Profile ℝ := fun _ => 0
  let M : ℝ := flow realStep n b s f t i - q + 1
  let g : Profile ℝ := fun y => if y = z then M else 0
  have e : flow realStep n b s f t i = flow realStep n b s g t i := by
    refine flow_near hn hst b hk fun y hy => ?_
    have : y ≠ z := fun h => hz (h ▸ hy)
    simp [f, g, this]
  have hg := (profile_max (b := b) (s := s) (t := t) (y := i) hn g).2
    (mem_image_of_mem (offer g) hcs)
  have : offer g (cs, z, q) = M + q := by simp [offer, g]
  rw [this, ← e] at hg
  simp only [M] at hg
  linarith

/-- Requirement (c): the run from the flat line is earned by one start. -/
theorem flat_start (hn : good n) (hst : s ≤ t) :
    ∃ z₀ q₀ : ℤ, passage n b s t z₀ i = (q₀ : WithBot ℤ) ∧
      flow realStep n b s (initialLine 0) t i ≤ q₀ := by
  obtain ⟨⟨cs, z₀, q⟩, hmem, hval⟩ :=
    (profile_max (b := b) (s := s) (t := t) (y := i) hn (initialLine 0)).1
  have hw : q ∈ weightsAt n b s t z₀ i := ⟨cs, hmem⟩
  have hle := best_weight hn hst hw
  have hne : passage n b s t z₀ i ≠ ⊥ := by
    intro h; rw [h] at hle; exact WithBot.not_coe_le_bot _ hle
  obtain ⟨q₀, hq₀, -⟩ := optimal_weight hn hst hne
  refine ⟨z₀, q₀, hq₀, ?_⟩
  rw [hq₀, WithBot.coe_le_coe] at hle
  have : offer (initialLine 0) (cs, z₀, q) = q := by simp [offer, initialLine]
  rw [← hval, this]
  exact_mod_cast hle

/-- Requirement (d) at one slope: the run from the line of slope u, with the
line removed at i, bounds every passage. -/
theorem tilted_bound (hn : good n) (hst : s ≤ t) (hq : passage n b s t z i = (q : WithBot ℤ))
    (u : ℝ) : (q:ℝ) + u * ((z:ℝ) - i) ≤ flow realStep n b s (initialLine u) t i - u * i := by
  obtain ⟨cs, hcs⟩ := passage_route hn hst hq
  have hg := (profile_max (b := b) (s := s) (t := t) (y := i) hn (initialLine u)).2
    (mem_image_of_mem (offer (initialLine u)) hcs)
  have : offer (initialLine u) (cs, z, q) = u * z + q := by simp [offer, initialLine]
  rw [this] at hg
  linarith

/-- The deterministic step in terms of runs. On the last r units suppose the
search from (t, i) is not deeper than k with 4 k ≤ C₀ r, the flat run earns at
least v r − ε r, the runs from the lines of slopes ± h, with the line removed,
are at most r (v + κ + ε), and the earlier profile varies by at most ε r within
C₀ r of i. Then no maximizing cut strays. -/
theorem not_strayed_of_runs {n : Counts} {B : Bits} {t r : Time} {i : ℤ} {k : ℕ}
    {v κ h ε δ C₀ : ℝ} (hn : good n) (hδ : 0 < δ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hκ : κ ≤ δ * h / 16) (hε : ε = δ * h / 100)
    (hk : ¬ chain n (t-r) k i (Ioc (t-r) t)) (h4 : 4 * (k:ℝ) ≤ C₀ * r)
    (h0 : v * r - ε * r ≤ flow realStep n (marks B) (t-r) (initialLine 0) t i)
    (hp : flow realStep n (marks B) (t-r) (initialLine h) t i - h * i ≤ r * (v + κ + ε))
    (hm : flow realStep n (marks B) (t-r) (initialLine (-h)) t i - (-h) * i ≤ r * (v + κ + ε))
    (he : ∀ z : ℤ, |(z:ℝ) - i| ≤ C₀ * r →
      |flow realStep n (marks B) 0 (initialLine 0) (t-r) z -
        flow realStep n (marks B) 0 (initialLine 0) (t-r) i| ≤ ε * r) :
    ¬ Strayed n B v t r i δ := by
  have hst : t - r ≤ t := tsub_le_self
  refine not_strayed hδ hh hh1 hκ hε (fun z q hq => passage_le_flow hn _ hst hq) ?_ ?_ ?_ he
  · intro z q hq
    have h1 := starts_near hn hst hk hq
    have h2 : |((z - i : ℤ) : ℝ)| ≤ ((4 * (k:ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  · obtain ⟨z₀, q₀, hq₀, hle⟩ := flat_start (b := marks B) (i := i) hn hst
    exact ⟨z₀, q₀, hq₀, h0.trans hle⟩
  · intro z q hq
    rcases abs_cases ((z:ℝ) - i) with ⟨e, _⟩ | ⟨e, _⟩
    · have := tilted_bound hn hst hq h
      rw [e]; linarith
    · have := tilted_bound hn hst hq (-h)
      rw [e]; linarith

end Traced

end TetrominoDeposition.Cell
