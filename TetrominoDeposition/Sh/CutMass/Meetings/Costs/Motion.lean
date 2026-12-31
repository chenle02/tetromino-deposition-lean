/- Le Chen. V.2. The whole path locates the cut, then its suffix controls displacement. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Ready
public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Replace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open Shells.Diameter

/-- One fixed choice of the two window parameters in FreeMotion. -/
def Motion (S : Scales) (T : Time) (n : Counts) (D s C l p : ℝ) : Prop :=
  ∀ a : Layer, Span (pre T) a → Span a (post 0) →
    ∀ H ∈ Icc s (time (post 0) - time a), ∀ q : History,
      path n a (post 0) q → |(q.start : ℝ)| ≤ D * S.W T →
      (∀ r, path n a (post 0) r → r.start = q.start → pay r ≤ pay q + S.B s) →
      ∀ c, Span a c → Span c (post 0) → time c - time a ≤ H →
        |(q.site c : ℝ) - q.start| ≤ C * S.W H * l ^ p

variable {S : Scales} {g : ℝ → ℝ} {F : Shells.Variables.Shape}
  {α D β ε C p L K : ℝ} {k : ℕ} {T : Time} {n : Counts} {A : Sources}
  {q : History} {a b : Layer}

lemma displacement (hs : S.Physical g) (hr : Ready S F α D β ε C p L K k T)
    (hn : good n) (hm : Motion S T n ((T:ℝ)^(D+1)) ((T:ℝ)^β) C (ell α D β T) p)
    (hA : ∀ i, |(A.site i : ℝ)| ≤ (T:ℝ)^D) (hq : Near T A (S.B ((T:ℝ)^β)) n q)
    (ha : q.On none a) (hb : q.On none b) (hh : (T:ℝ)^β ≤ time b - time a) :
    |(q.site a : ℝ)| ≤ (T:ℝ)^(D+1) * S.W T ∧
    |(q.site b : ℝ) - q.site a| ≤ C * S.W (time b-time a) * ell α D β T ^ p := by
  have ht := zero_lt_one.trans_le (hs.t₀_ge.trans hr.big)
  have hw := power_width_pos hs ht
  have hi : a ∈ Icc (pre T) (post 0) := by rw [← hq.1.2.1,← hq.1.2.2]; exact ha.2
  have hj : b ∈ Icc (pre T) (post 0) := by rw [← hq.1.2.1,← hq.1.2.2]; exact hb.2
  have he : time (post 0) = 0 := by change -(↑(0:Time):ℝ) = 0; simp
  have he' : time (pre T) = -(T:ℝ) := rfl
  have hle : time a ≤ 0 := (Prod.Lex.monotone_fst _ _ hi.2).trans_eq he
  have hle' : time b ≤ 0 := (Prod.Lex.monotone_fst _ _ hj.2).trans_eq he
  have hab : a ≤ b := Prod.Lex.le_iff.mpr (.inl (show time a < time b from
    sub_pos.mp ((Real.rpow_pos_of_pos ht β).trans_le hh)))
  have h₁ : Span (pre T) a := ⟨(span_instant T).1,ha.1,hi⟩
  have h₂ : Span a (post 0) := ⟨ha.1,(span_instant 0).2.1,hi.2,le_rfl⟩
  have h₃ : Span (pre T) (pre T) := ⟨h₁.1,h₁.1,le_rfl,hi.1.trans hi.2⟩
  have h₄ : |(q.start:ℝ)| ≤ (T:ℝ)^(D+1) * S.W T / 2 := by
    obtain ⟨_,⟨i,hi,_⟩,_⟩ := hq.2
    rw [hi]
    exact (hA i).trans hr.start
  have h₅ := hm _ h₃ (Site.full_span T) T ⟨hr.short,by rw [he,he']; linarith⟩ q hq.1
    (h₄.trans (half_le_self (by positivity))) (fun _ => compare hn hq)
    a h₁ h₂ (by rw [he']; linarith)
  have h₆ : |(q.site a:ℝ)| ≤ (T:ℝ)^(D+1) * S.W T := by
    have h₇ := mul_le_mul_of_nonneg_right hr.move hw.le
    linarith only [h₄,h₅,h₇,abs_sub_abs_le_abs_sub (q.site a:ℝ) (q.start:ℝ)]
  refine ⟨h₆,?_⟩
  have h₇ := hm a h₁ h₂ (time b-time a) ⟨hh,by rw [he]; linarith⟩ _
    (cut_path hq.1 ha.1 hi).2.1 h₆ (fun _ => suffix hn hq ha)
    b ⟨ha.1,hb.1,hab,hj.2⟩ ⟨hb.1,h₂.2.1,hj.2,le_rfl⟩ le_rfl
  rw [CuttingPlanarity.site_piece hq.1.1.2.2.2.1 (show b ∈ Icc a (post 0) from ⟨hab,hj.2⟩)] at h₇
  exact h₇

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
