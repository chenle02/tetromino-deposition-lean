/-
Le Chen. Probability of the common shortfall on the line. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Association
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Shortfall

open Graphical Confined Box Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

lemma except_half {F : Set Ω} (hf : P.real F ≤ 1/2) : (1/2:ℝ) ≤ P.real Fᶜ := by
  have h := measureReal_union_le (μ:=P) F Fᶜ
  rw [union_compl_self,probReal_univ] at h
  linarith only [h,hf]

lemma line_bound {s : Time} {k : ℕ} {v δ t₁ D K A d : ℝ} {B p : ℝ → ℝ}
    (hm : MarkedClocks α P N M) (hb : Box.lineShortfall P N M v B δ t₁ p)
    (hpos : 0 < B (s:ℝ)) (hk : 0 < k) (ha : 1 ≤ A) (hp : 0 < p A)
    (hK : K ≤ (1/8)*d)
    (ht : t₁ ≤ (s:ℝ)/(k:ℝ)) (hw : d*(B (s:ℝ))^2 ≤ A*(B ((s:ℝ)/(k:ℝ)))^2)
    (he : K * B (s:ℝ) ≤ (k:ℝ) * (δ * B ((s:ℝ)/(k:ℝ))))
    (hf : P.real {ω | Escape.far 0 s v (B (s:ℝ)) 0 D d (N ω) (M ω)} ≤ 1/2) :
    let b := B (s:ℝ)
    (1/2:ℝ) * (p A)^k ≤ P.real {ω | ¬ onLine s (exitStarts 0 (D*b^2),0,0)
      (v*(s:ℝ)-K*b) (N ω) (M ω)} := by
  intro b
  let l := (s:ℝ)/(k:ℝ)
  have hpart (i : ℕ) (_ : i < k) :
      p A ≤ P.real {ω | blocked (cut s k i) (cut s k (i+1)) (A*(B l)^2)
        (v*l-δ*B l) (N ω) (M ω)} := by
    have hlen := duration s k i
    have h := translated hm hb ha (cut_mono s k (Nat.le_succ i)) (hlen.symm ▸ ht)
    dsimp only at h
    rw [hlen] at h
    exact h
  have hnear : (1/2:ℝ) ≤ P.real {ω | ¬ Escape.far 0 s v b 0 D d (N ω) (M ω)} :=
    except_half hf
  refine (joint hm hp hnear hpart).trans (measureReal_mono ?_ (measure_ne_top P _))
  rintro ω ⟨hfar,hcell⟩
  exact (blocked_zero _ _ _ _ _).mp (combine hk hpos hK hw he hfar hcell)

end TetrominoDeposition.Ring.Shortfall
