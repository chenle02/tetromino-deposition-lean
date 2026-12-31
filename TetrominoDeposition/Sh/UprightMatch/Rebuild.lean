/-
Le Chen. T:sh-order, I14b, I14c. The bar form of Exchange/MatchRebuild.
-/
module

public import TetrominoDeposition.Sh.UprightMatch.Defs
public import TetrominoDeposition.Sh.UprightMatch.Compare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.MatchPort

open Exchange Exchange.Match

open Shells Shells.Variables Exchange.System

variable {s : System} {J J' : Bool} {p q t : History} {a b : Layer} {c c' g v B : ℝ}

/-- The cost of a path of the class, its offer included, is m_J and its slack. -/
lemma runs_cost (hp : s.Runs none J p c) :
    (cost v p) - c = classCost s v J + ((Windows.best s J) - (c + (pay p))) := by
  have hd : p.duration = s.rest+s.cut.1 := by
    rw [History.duration,hp.1.2.1,hp.1.2.2]
    change s.rest - -s.cut.1 = _
    ring
  rw [classCost,cost,hd]
  ring

/-- Follow the witness p up to a, the middle t up to b, then the witness q. The path runs
in the class of p, has the sites of its three parts, and its slack is the sum of the
normalized costs P of the prefix and Q of the suffix, and the cost of the middle. -/
theorem rebuilt (hc : Cutting s.axis) (hp : s.Runs none J p c) (hq : s.Runs none J' q c')
    (h1 : p.On none a) (h2 : q.On none b)
    (ht : Endpoints s.axis none a b (p.site a) (q.site b) t) {κ P Q : ℝ}
    (hP : (cost v (p.restrict p.first a)) - c = classCost s v J - κ + P*B)
    (hQ : (cost v (q.restrict b q.last)) = κ + Q*B) :
    let u := detour p t q a b
    s.Runs none J u c ∧ (∀ d ∈ Icc p.first a, u.site d = p.site d) ∧
      (∀ d ∈ Icc a b, u.site d = t.site d) ∧ (∀ d ∈ Icc b q.last, u.site d = q.site d) ∧
      (Windows.best s J) - (c + (pay u)) = P*B + (cost v t) + Q*B := by
  intro u
  have hu := detour_runs hc hp hq h1 h2 ht
  obtain ⟨_,s1,s3⟩ := detour_path hc hp.1.1 hq.1.1 h1 h2 ht
  have e1 := cut_endpoints hc hp.1.1 (on_first hp.1.1) h1 h1.2.1
  have e2 := cut_endpoints hc hq.1.1 h2 (on_last hq.1.1) h2.2.2
  have e3 := join_endpoints hc ht e2
  have hab : a ≤ b := ht.1.2.1.symm.trans_le (ht.1.1.2.2.1.trans_eq ht.1.2.2)
  refine ⟨hu,s1,fun d hd => ?_,s3,?_⟩
  · exact ((join_sites hc e1 e3).2 d ⟨hd.1,hd.2.trans h2.2.2⟩).trans
      ((join_sites hc ht e2).1 d hd)
  · have h3 := runs_cost (v := v) hu
    have h4 : (cost v u) = _ := detour_cost ht.1.2.1 ht.1.2.2 v
    change (cost v u) - c = _ at h3
    linarith

/-- E:tt-reconstruct. V is the cost of a path in the changed clocks, split at the four
strips. The outer normalized costs cancel. What is left is the slack y of the rebuilt
path and the loss x of a prefix from the wrong class, up to the errors e and ε. -/
theorem account {V m κ pk qk pl ql s₁ s₂ s₃ s₄ e ε x y u₀ b₁ j₁ b₂ τ τ' b₃ j₂ b₄ u₁ : ℝ}
    (hV : V = u₀+b₁+j₁+b₂+τ+b₃+j₂+b₄+u₁)
    (h0 : m - κ + (pk + x - ε)*B ≤ u₀) (h1 : (-s₁ + -pk - e)*B ≤ b₁) (hj : -(ε*B) ≤ j₁)
    (h2 : (-s₂ + pl - e)*B ≤ b₂) (h3 : (-s₃ + ql - e)*B ≤ b₃) (hj' : -(ε*B) ≤ j₂)
    (h4 : (-s₄ + -qk - e)*B ≤ b₄) (h5 : κ + (qk - ε)*B ≤ u₁)
    (hτ : τ' ≤ τ + ε*B) (hy : y*B = pl*B + τ' + ql*B) :
    (y + x - (4*e+5*ε))*B ≤ V - (m - (s₁+s₂+s₃+s₄)*B) := by
  linarith

/-- The conclusion for a path of nearly least cost: the prefix is in the right class and
the rebuilt path has slack less than ξ'. -/
theorem right_class {V M y ξ ξ' ζ : ℝ} {i : Bool} (hB : 0 < B) (hy : 0 ≤ y)
    (h : (y + (if i = J then 0 else ξ) - ζ)*B ≤ V - M) (hV : V - M ≤ ζ*B)
    (hξ : ξ' ≤ ξ) (hζ : 2*ζ < ξ') : i = J ∧ y < ξ' := by
  have h1 := le_of_mul_le_mul_right (h.trans hV) hB
  by_cases hi : i = J
  · rw [ite_eq_left hi] at h1
    exact ⟨hi,by linarith⟩
  · rw [ite_eq_right hi] at h1
    linarith

end TetrominoDeposition.Sh.Upright.MatchPort
