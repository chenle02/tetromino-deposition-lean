/-
Le Chen. The outer pieces of the comparison. From the time distance 2r on the changed
clocks of the assignment (k,l) are those of k, so the witnesses of k are paths of them there,
with no condition on their range. And the cost of each middle piece from above. Its allowance
uses the lower bound of a first triple of test 1, so `carry` needs a second triple.
-/
module

public import TetrominoDeposition.Exchange.MatchCrossings
public import TetrominoDeposition.Exchange.MatchAssign

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables

lemma hole_le {S : Scales} {r D h : ℝ} (z : Tag) (hh : 0 ≤ h*r) :
    (hole S r D h z : ℝ) ≤ h*r := by
  unfold hole
  split_ifs
  · rw [Real.coe_toNNReal _ hh]
  · simpa using hh

/-- At the times |t| ≥ 2r the changed and filled assignment (k,l) has the launches of k. -/
theorem outer_same {S : Scales} {r D h : ℝ} {Z Z' f : Copies} {pts : Bool → Set (ℝ × Tag)}
    (hr : 0 < r) (h0 : 0 ≤ h) (h1 : h ≤ 1) (hZ : ∀ k, RegularAxis (side k Z))
    (hZ' : ∀ k, RegularAxis (side k Z'))
    (hf : ∀ k, RegularAxis (side k (fillAt (hole S r D h) Z f)))
    (ha : ∀ k t z, Launch (side k Z') t z ↔ Launch (side k Z) t z ∨ (t,z) ∈ pts k)
    (ho : ∀ k, ∀ q ∈ pts k, (hole S r D h q.2:ℝ) < |q.1|) (hp : ∀ k, ∀ q ∈ pts k, |q.1| < 2*r)
    (k l : Bool) {t : ℝ} (ht : 2*r ≤ |t|) (z : Tag) :
    Launch (assigned S r D (fillAt (hole S r D h) Z' f) k l) t z ↔ Launch (side k Z) t z := by
  have b1 : ¬ |t| ≤ (hole S r D 1 z : ℝ) := by
    have := hole_le (S := S) (D := D) (h := 1) z (by linarith : 0 ≤ 1*r)
    linarith
  have b2 : ¬ |t| ≤ (hole S r D h z : ℝ) := by
    have h2 := hole_le (S := S) (D := D) z (mul_nonneg h0 hr.le)
    have h3 := mul_le_mul_of_nonneg_right h1 hr.le
    linarith
  have hn : (t,z) ∉ seen S r D pts k l := by
    simp only [seen,mem_ofPred_eq,ite_eq_right b1]
    exact fun hq => (hp k _ hq).not_ge ht
  rw [assigned_adds hZ hZ' hf ha ho,or_iff_left hn,assigned_launch fun k => counted (hf k),
    ite_eq_right b1]
  have e : side k (fillAt (hole S r D h) Z f) = Cell.refill (hole S r D h) (side k Z)
      (side k (fillAt (hole S r D h) Z f)) := by
    rw [side_fill,refill_refill]
  rw [e,refill_launch (counted (hZ k)) (counted (hf k)),ite_eq_right b2]

/-- A witness of k up to -2r and from 2r on is a path of the changed clocks. -/
theorem outer_carry {X Y : AxisZ} {r : ℝ} {q : History} (hc : Cutting X)
    (hq : q.Valid X none) (h : ∀ t, 2*r ≤ |t| → ∀ z, (Launch X t z ↔ Launch Y t z))
    (o1 : q.On none (before (-(2*r)))) (o2 : q.On none (before (2*r))) :
    Endpoints Y none q.first (before (-(2*r))) (q.site q.first) (q.site (before (-(2*r))))
        (q.restrict q.first (before (-(2*r)))) ∧
      Endpoints Y none (before (2*r)) q.last (q.site (before (2*r))) (q.site q.last)
        (q.restrict (before (2*r)) q.last) := by
  constructor
  · refine persist_ends (cut_endpoints hc hq (on_first hq) o1 o1.2.1) fun t _ h2 e => h t ?_ _
    have := PassageAgreement.after_le_before.mp h2
    exact le_abs.mpr (.inr (by linarith))
  · refine persist_ends (cut_endpoints hc hq o2 (on_last hq) o2.2.2) fun t h1 _ e => h t ?_ _
    exact le_abs.mpr (.inl (Windows.before_iff.mp h1))

/-- One middle piece from above, from the sum and the lower bound of the other. -/
lemma single_upper {n₀ n₂ C L η B : ℝ} (h : n₀ + η*B + n₂ ≤ C*B) (hη : 0 ≤ η*B)
    (l₀ : -(L*B) ≤ n₀) (l₂ : -(L*B) ≤ n₂) : n₀ ≤ (C+L)*B ∧ n₂ ≤ (C+L)*B := by
  constructor <;> linarith

/-- The offset of the prefix itself exceeds that of the suffix by at most τ. So `first_offset`
holds with the offset `lead`, at the price τ. -/
lemma lead_fore {S : Scales} {v r K τ : ℝ} {s : System} {q : Bool → History} {c : Bool → ℝ}
    (hB : 0 < S.B r) (h : Witnesses s r (S.W r) (S.B r) K τ q c) (hA : s.Admissible) (κ : ℝ)
    (i : Bool) {x : ℝ} (hx : (q i).On none (before x)) :
    lead (S.B r) κ (classCost s v i)
        (((q i).restrict (q i).first (before x)).cost v - c i) ≤
      fore v (S.B r) κ (q i) x + τ := by
  rw [lead,div_le_iff₀ hB]
  have := (fore_cost (v := v) hB h hA κ i hx).2
  linarith

end TetrominoDeposition.Exchange.Match
