/-
Le Chen. E:tt-reconstruct for a run of the changed clocks with a portion in each of the
four strips. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchLayers
public import TetrominoDeposition.Exchange.MatchRebuild
public import TetrominoDeposition.Exchange.MatchTau

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ)
open Shells Shells.Variables Exchange.System

variable {Y : AxisZ} {o : ZeroOption} {s : System} {i : Bool} {p q q' t : History}
  {t₀ t₁ : Fin 4 → ℝ} {a b : Layer}

/-- Here p is the run of the changed clocks Y, and q and q' are the witnesses of the classes
i and A in the original system s of the inner clocks. The path t replaces the central part
of p. The bounds of the parts are those of `prefix_low`, `follow_wrong`, `suffix_low`,
`strip_portion` and `short_low`. The rebuilt path runs in the class i of s, follows q, t and
q', and its slack y B satisfies E:tt-reconstruct. -/
theorem reconstruct (hY : Cutting Y) (hp : p.Valid Y o) (h01 : ∀ j, t₀ j ≤ t₁ j)
    (hlt : ∀ j k, j < k → t₁ j < t₀ k) (h0 : ∀ j, p.On o (before (t₀ j)))
    (h1 : ∀ j, p.On o (after (t₁ j)))
    (hA : s.Admissible) (hc : Cutting s.axis) {c c' v B : ℝ} (hB : 0 < B)
    (hq : s.Runs none i q c) (hq' : s.Runs none true q' c') (qa : q.On none a)
    (qb : q'.On none b) (ht : Endpoints s.axis none a b (q.site a) (q'.site b) t)
    {g m κ κ' pk qk pl ql e ε x : ℝ} {σ : Fin 4 → ℝ}
    (hP : (q.restrict q.first a).cost v - c = classCost s v i - κ' + pl*B)
    (hQ : (q'.restrict b q'.last).cost v = κ' + ql*B)
    (hu : m - κ + (pk + x - ε)*B ≤ (p.restrict p.first (before (t₀ 0))).cost v - g)
    (hw : κ + (qk - ε)*B ≤ (p.restrict (after (t₁ 3)) p.last).cost v)
    (r₁ : (-σ 0 + -pk - e)*B ≤ (p.restrict (before (t₀ 0)) (after (t₁ 0))).cost v)
    (r₂ : (-σ 1 + pl - e)*B ≤ (p.restrict (before (t₀ 1)) (after (t₁ 1))).cost v)
    (r₃ : (-σ 2 + ql - e)*B ≤ (p.restrict (before (t₀ 2)) (after (t₁ 2))).cost v)
    (r₄ : (-σ 3 + -qk - e)*B ≤ (p.restrict (before (t₀ 3)) (after (t₁ 3))).cost v)
    (j₁ : -(ε*B) ≤ (p.restrict (after (t₁ 0)) (before (t₀ 1))).cost v)
    (j₂ : -(ε*B) ≤ (p.restrict (after (t₁ 2)) (before (t₀ 3))).cost v)
    (hτ : t.cost v ≤ (p.restrict (after (t₁ 1)) (before (t₀ 2))).cost v + ε*B) :
    let u := detour q t q' a b
    ∃ y : ℝ, 0 ≤ y ∧ s.best i - (c + u.reward) = y*B ∧ s.Runs none i u c ∧
      (∀ d ∈ Icc q.first a, u.site d = q.site d) ∧ (∀ d ∈ Icc a b, u.site d = t.site d) ∧
      (∀ d ∈ Icc b q'.last, u.site d = q'.site d) ∧
      (y + x - (4*e+5*ε))*B ≤ p.cost v - g - (m - (∑ j, σ j)*B) := by
  intro u
  obtain ⟨hr,s1,s2,s3,hs⟩ := rebuilt hc hq hq' qa qb ht hP hQ
  have h4 := four_parts hY hp h01 hlt h0 h1 v
  have e1 : (s.best i - (c + u.reward))/B*B = s.best i - (c + u.reward) :=
    div_mul_cancel₀ _ hB.ne'
  refine ⟨(s.best i - (c + u.reward))/B,div_nonneg ?_ hB.le,e1.symm,hr,s1,s2,s3,?_⟩
  · linarith [runs_best hA hr]
  rw [Fin.sum_univ_four]
  refine account (V := p.cost v - g)
    (u₀ := (p.restrict p.first (before (t₀ 0))).cost v - g) (by rw [h4]; ring) hu r₁ j₁ r₂ r₃ j₂ r₄ hw hτ ?_
  rw [e1]
  exact hs

end TetrominoDeposition.Exchange.Match
