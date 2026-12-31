/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchReconstruct.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Layers
public import TetrominoDeposition.Sh.UprightMatch.Rebuild
public import TetrominoDeposition.Sh.UprightMatch.Tau

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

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
    (hA : (Able s)) (hc : Cutting s.axis) {c c' v B : ℝ} (hB : 0 < B)
    (hq : s.Runs none i q c) (hq' : s.Runs none true q' c') (qa : q.On none a)
    (qb : q'.On none b) (ht : Endpoints s.axis none a b (q.site a) (q'.site b) t)
    {g m κ κ' pk qk pl ql e ε x : ℝ} {σ : Fin 4 → ℝ}
    (hP : (cost v (q.restrict q.first a)) - c = classCost s v i - κ' + pl*B)
    (hQ : (cost v (q'.restrict b q'.last)) = κ' + ql*B)
    (hu : m - κ + (pk + x - ε)*B ≤ (cost v (p.restrict p.first (before (t₀ 0)))) - g)
    (hw : κ + (qk - ε)*B ≤ (cost v (p.restrict (after (t₁ 3)) p.last)))
    (r₁ : (-σ 0 + -pk - e)*B ≤ (cost v (p.restrict (before (t₀ 0)) (after (t₁ 0)))))
    (r₂ : (-σ 1 + pl - e)*B ≤ (cost v (p.restrict (before (t₀ 1)) (after (t₁ 1)))))
    (r₃ : (-σ 2 + ql - e)*B ≤ (cost v (p.restrict (before (t₀ 2)) (after (t₁ 2)))))
    (r₄ : (-σ 3 + -qk - e)*B ≤ (cost v (p.restrict (before (t₀ 3)) (after (t₁ 3)))))
    (j₁ : -(ε*B) ≤ (cost v (p.restrict (after (t₁ 0)) (before (t₀ 1)))))
    (j₂ : -(ε*B) ≤ (cost v (p.restrict (after (t₁ 2)) (before (t₀ 3)))))
    (hτ : (cost v t) ≤ (cost v (p.restrict (after (t₁ 1)) (before (t₀ 2)))) + ε*B) :
    let u := detour q t q' a b
    ∃ y : ℝ, 0 ≤ y ∧ (Windows.best s i) - (c + (pay u)) = y*B ∧ s.Runs none i u c ∧
      (∀ d ∈ Icc q.first a, u.site d = q.site d) ∧ (∀ d ∈ Icc a b, u.site d = t.site d) ∧
      (∀ d ∈ Icc b q'.last, u.site d = q'.site d) ∧
      (y + x - (4*e+5*ε))*B ≤ (cost v p) - g - (m - (∑ j, σ j)*B) := by
  intro u
  obtain ⟨hr,s1,s2,s3,hs⟩ := rebuilt hc hq hq' qa qb ht hP hQ
  have h4 := four_parts hY hp h01 hlt h0 h1 v
  have e1 : ((Windows.best s i) - (c + (pay u)))/B*B = (Windows.best s i) - (c + (pay u)) :=
    div_mul_cancel₀ _ hB.ne'
  refine ⟨((Windows.best s i) - (c + (pay u)))/B,div_nonneg ?_ hB.le,e1.symm,hr,s1,s2,s3,?_⟩
  · linarith [runs_best hA hr]
  rw [Fin.sum_univ_four]
  refine account (V := (cost v p) - g)
    (u₀ := (cost v (p.restrict p.first (before (t₀ 0)))) - g) (by rw [h4]; ring) hu r₁ j₁ r₂ r₃ j₂ r₄ hw hτ ?_
  rw [e1]
  exact hs

end TetrominoDeposition.Sh.Upright.MatchPort
