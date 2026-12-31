/-
Le Chen. A part of the proof: `Exchange/MatchStrips` (X10) with the units
of space and of cost apart. Only the declarations that contain the units are here; the others
are imported.
-/
module

public import TetrominoDeposition.Exchange.MatchStrips
public import TetrominoDeposition.Mix.CutMatchPortions
public import TetrominoDeposition.Exchange.MatchPortions

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.CutMatching

open Exchange Exchange.Match

open Cell (AxisZ Tag)
open Shells Shells.Variables Shells.Lines

/-- What a path does in the strip from a to a+dr: it follows the line l between the times t₀
and t₁, which are close to the ends of the strip. -/
structure Follow (S : Spans) (v a d e s D r : ℝ) (l : Datum) (p : History) (t₀ t₁ : ℝ) :
    Prop where
  first : t₀ ≤ a+e*r
  last : a+(d-e)*r ≤ t₁
  cost : (-s+l.2.2-e)*S.B r ≤ (p.restrict (before t₀) (after t₁)).cost v
  start : |(p.site (before t₀):ℝ)/S.W r - l.1| ≤ (1+D)*e
  stop : |(p.site (after t₁):ℝ)/S.W r - l.2.1| ≤ (1+D)*e

theorem four_strips {Y : AxisZ} {o : ZeroOption} {p : History} {Q : Set (ℝ × Tag)}
    {N : Fin 4 → Set (ℝ × Tag)} (hY : Cutting Y) (hp : p.Valid Y o) {S : Spans}
    {v r e H D δ : ℝ} {a d s : Fin 4 → ℝ} {k : Fin 4 → ℕ} {l : ∀ i, Fin (k i) → Datum}
    (hl : ∀ i, Single S v (a i) r (d i) e (s i) H (l i) (N i) Y)
    (hA : ∀ i, Allowed D δ (d i) (l i)) (hr : 0 < r) (hd : ∀ i, 0 < d i) (hB : 0 ≤ S.B r)
    (hH : 0 ≤ H+D+e) (hQ : ∀ q ∈ Q, Launch Y q.1 q.2)
    (hN : ∀ i, ∀ q ∈ Q, q.1 ∈ Ioo (a i) (a i+d i*r) → q ∈ N i)
    (hz : ∀ i, a i+d i*r ≤ 0 ∨ 0 ≤ a i) {t₀ t₁ : Fin 4 → ℝ}
    (h : ∀ i, t₀ i ∈ Ioo (a i) (a i+d i*r) ∧ t₁ i ∈ Ioo (a i) (a i+d i*r) ∧ t₀ i ≤ t₁ i ∧
      p.On o (before (t₀ i)) ∧ p.On o (after (t₁ i)) ∧ Used Q p (t₀ i) ∧
      (p.restrict (before (t₀ i)) (after (t₁ i))).cost v ≤ (H - s i)*S.B r) :
    ∃ j : ∀ i, Fin (k i), ∀ i, Follow S v (a i) (d i) e (s i) D r (l i (j i)) p (t₀ i) (t₁ i) := by
  have key (i : Fin 4) : ∃ j : Fin (k i),
      Follow S v (a i) (d i) e (s i) D r (l i j) p (t₀ i) (t₁ i) := by
    obtain ⟨m0,m1,h01,o0,o1,hu,hc⟩ := h i
    obtain ⟨g0,g1,j,c,c0,c1⟩ := strip_use hY hp (hl i) (hA i) hr (hd i) hB hH hQ
      (fun q hq e => hN i q hq (e ▸ m0)) o0 o1 h01 hu m0.1.le m1.2.le
      ((hz i).imp (fun z => m1.2.trans_le z) fun z => z.trans_lt m0.1) hc
    exact ⟨j,g0,g1,c,c0,c1⟩
  exact ⟨fun i => (key i).choose,fun i => (key i).choose_spec⟩

variable {S : Spans} {v a a' d d' e s s' D r : ℝ} {l l' : Datum} {p : History}
  {t₀ t₁ u₀ u₁ : ℝ}

/-- The crude bound on the portion, from the bound D on the offsets of the lines. -/
lemma Follow.crude (h : Follow S v a d e s D r l p t₀ t₁) (hB : 0 ≤ S.B r)
    (hD : |l.2.2| ≤ D) : (-(D+e) - s)*S.B r ≤ (p.restrict (before t₀) (after t₁)).cost v :=
  (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hD).1]) hB).trans h.cost

/-- Between two strips with a common face the path spends at most the time 2er. -/
lemma Follow.gap (h : Follow S v a d e s D r l p t₀ t₁)
    (h' : Follow S v a' d' e s' D r l' p u₀ u₁) (ha : a+d*r = a') :
    u₀ - t₁ ≤ 2*e*r := by
  have h1 := h.last
  have h2 := h'.first
  rw [sub_mul] at h1
  linarith

end TetrominoDeposition.Mix.CutMatching
