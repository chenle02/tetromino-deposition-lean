/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. Shrinking the cone inside
a single comparison event.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofPieces
public import TetrominoDeposition.Sh.UprightOrdinaryProofContinuation
public import TetrominoDeposition.Shells.Variables.Perspective
public import TetrominoDeposition.Shells.Intervals.Extend

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

open Dual Topology

universe u

variable {S : Scales} {g : ℝ → ℝ} {F : Variables.Shape} {B₀ q l : ℝ}

/-- After choosing the jump factor and the error, choose a shape with
both cutoff and slope below those of the given cost comparison. -/
lemma smaller (h : Standing S g) :
    ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ q l, cone g q l →
      ∃ F : Variables.Shape, F.Valid S g B₀ ∧ F.q ≤ q ∧ F.slope ≤ l := by
  obtain ⟨B, hB, C, -, hC⟩ := deterministicDual S g h
  refine ⟨B, hB, ?_⟩
  intro q l hc
  obtain ⟨r, ⟨F, hf, hq, hsl, -⟩, hu, hb, hr⟩ := (hC.and
    ((h.u_tendsto.eventually (gt_mem_nhds hc.1)).and
      (((tendsto_of_physical h.physical).eventually_ge_atTop (C/l)).and
        (eventually_gt_atTop 0)))).exists
  refine ⟨F, hf, hq.le.trans (le_of_lt hu), hsl.trans ?_⟩
  rw [div_le_iff₀ (h.B_pos hr), mul_comm]
  exact (div_le_iff₀ hc.2.1).mp hb

lemma dominated (h : Standing S g) (hc : cone g q l)
    (hf : F.Valid S g B₀) (hl : F.slope ≤ l) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    F.Φ t x ≤ shape g q l t x := by
  rw [shape_eq h hc ht]
  apply hf.test ht
  intro p hp
  exact h.le_Phi hc.2.1.le ⟨(neg_le_neg hl).trans hp.1, hp.2.trans hl⟩

lemma uncut (hf : F.Valid S g B₀) {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ F.q * t) :
    F.Φ t x = t * phi g (x/t) := by
  have h1 : |x/t| ≤ F.q * 1 := by
    rw [abs_div, abs_of_pos ht, mul_one]
    exact (div_le_iff₀ ht).mpr hx
  have hl : IsLUB (values g (x/t)) (F.Φ 1 (x/t)) := by
    simpa [values] using hf.cone 1 (x/t) one_pos h1
  rw [hf.at_ratio ht, phi, hl.sSup_eq]

lemma before_end {e : Time} {T : ℝ} {d : Layer}
    (hd : time d ≤ -((e : ℝ)+T)+T) : d ≤ Anchor.post 0 := by
  unfold Anchor.post
  apply Shells.Intervals.le_after
  simp only [NNReal.coe_zero, neg_zero]
  linarith [show (0 : ℝ) ≤ e from e.2]

/-- The cost input is used on its own event, with no change of centre
or error budget. At duration zero we use the ordinary length bound. -/
lemma estimate (geom : Geometry) (h : Standing S g) (hc : cone g q l)
    (hf : F.Valid S g B₀) (hq : F.q ≤ q) (hl : F.slope ≤ l)
    {ε C : ℝ} {k : ℕ} {e : Time} {T z y : ℝ} {n : Counts}
    (hε : ε ≤ 1) (hn : good n) (cmp : CostComparison S g q l ε C k e T z y n) :
    Estimate S (g 0) F ε C k (-((e : ℝ)+T)) T z y (Anchor.axis n) := by
  constructor
  · intro p hp _ hb he
    have hs : Anchor.Span p.first p.last := ⟨hp.1, hp.2.1, hp.2.2.1, before_end hb⟩
    obtain ⟨-, hlow, hhigh, -⟩ := ((geom.2 n hn).2 _ _ hs).2.2 p ⟨hp,rfl,rfl⟩
    have hlen : (p.steps.length : ℝ) ≤ 2 := by exact_mod_cast instant_length hp he
    rw [cost, History.duration, he, sub_self, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (le_trans (by positivity) hlow)]
    exact hhigh.trans hlen
  · intro a b ha hb ha' hb' ht i j t x A
    have hs : inside e T a b :=
      ⟨⟨ha,hb,(earlier ht).le,before_end hb'⟩,ha',by linarith⟩
    have ht0 : 0 < t := sub_pos.mpr ht
    obtain ⟨lower, upper⟩ := cmp a b hs ht i j
    constructor
    · intro p hp
      have hh := mul_le_mul_of_nonneg_left (dominated h hc hf hl ht0.le x) (sub_nonneg.mpr hε)
      exact (sub_le_sub_right hh _).trans (lower p hp.1 hp.2.1 hp.2.2)
    · intro hx he
      obtain ⟨p, hp, hi, hj, hcost⟩ := upper (hx.trans (mul_le_mul_of_nonneg_right hq ht0.le)) he
      exact ⟨p, ⟨hp, hi, hj⟩, by rw [uncut hf ht0 hx, ← mul_assoc]; exact hcost⟩

end TetrominoDeposition.Sh.Upright.Ordinary
