/-
Le Chen. T:sh-order, I13e–g. D3. Adjusted upright costs, following Lines.Hits with
upright rewards. Book, Chapter 20. Adapts Sh.AnchorCrossings.Pieces.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Pay
public import TetrominoDeposition.Shells.Lines.Used

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)

namespace Charges
open Lines (Listed after_le_before)
open Diameter (splice_before_lt_after)
variable {N : Points} {p : History} {v σ : ℝ} {Y : AxisZ}
  {n : ℕ} {q : ℕ → ℝ × Tag}

lemma whole_pay {a b : Layer} (cut : Cutting Y) (hp : p.Valid Y none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) (v : ℝ) :
    cost v p = cost v (p.restrict p.first a) + cost v (p.restrict a b) +
      cost v (p.restrict b p.last) := by
  simp only [cost,splice_pay cut hp ha hb hw]
  dsimp only [History.duration,History.restrict]
  ring

/-- The cost from the launch i through the launch j, plus σ for each of the panels m i to
m j. -/
def part (p : History) (v σ : ℝ) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) (i j : ℕ) : ℝ :=
  cost v (p.restrict (before (q i).1) (after (q j).1))+σ*((m j:ℝ)-m i+1)

/-- The cost between the launches k and k+1, plus σ for each panel between. This number of
panels is -1 when both are in one panel. -/
def rest (p : History) (v σ : ℝ) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) (k : ℕ) : ℝ :=
  cost v (p.restrict (after (q k).1) (before (q (k+1)).1))+σ*((m (k+1):ℝ)-m k-1)

theorem part_split (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (m : ℕ → ℕ) (i k j : ℕ) (hik : i ≤ k) (hkj : k < j) (hj : j ≤ n) :
    part p v σ q m i j = part p v σ q m i k+rest p v σ q m k+part p v σ q m (k+1) j := by
  have f₁ := (h.hit i (hik.trans (hkj.le.trans hj))).2.1
  have f₂ := (h.hit j hj).2.2.1
  have g₁ : before (q i).1 ≤ after (q k).1 :=
    (Interior.cyl_before (h.le hik (hkj.le.trans hj))).trans (splice_before_lt_after _).le
  have g₂ : after (q k).1 ≤ before (q (k+1)).1 :=
    after_le_before (h.lt k (k+1) k.lt_succ_self (hkj.trans_le hj))
  have g₃ : before (q (k+1)).1 ≤ after (q j).1 :=
    (Interior.cyl_before (h.le hkj hj)).trans (splice_before_lt_after _).le
  have l₁ : IsLayer none (before (q i).1) := .inl rfl
  have l₂ : IsLayer none (after (q k).1) := .inr (.inl rfl)
  have l₃ : IsLayer none (before (q (k+1)).1) := .inl rfl
  have l₄ : IsLayer none (after (q j).1) := .inr (.inl rfl)
  have e₁ := splice_cost_split cut hp l₁ l₂ l₄ ⟨f₁,g₁.trans (g₂.trans g₃),f₂⟩ g₁
    (g₂.trans g₃) v
  have e₂ := splice_cost_split cut hp l₂ l₃ l₄ ⟨f₁.trans g₁,g₂.trans g₃,f₂⟩ g₂ g₃ v
  unfold part rest
  rw [e₁,e₂]
  ring

/-- The whole cost, with σ K for all panels: the outside parts take the panels before the
first and after the last used launch. -/
theorem part_whole (h : Listed N p n q) (cut : Cutting Y) (hp : p.Valid Y none)
    (m : ℕ → ℕ) (K : ℕ) :
    cost v p+σ*K = (cost v (p.restrict p.first (before (q 0).1))+σ*m 0)+
      part p v σ q m 0 n+(cost v (p.restrict (after (q n).1) p.last)+σ*((K:ℝ)-m n-1)) := by
  have f₁ := (h.hit 0 n.zero_le).2.1
  have f₂ := (h.hit n le_rfl).2.2.1
  have g : before (q 0).1 ≤ after (q n).1 :=
    (Interior.cyl_before (h.le n.zero_le le_rfl)).trans (splice_before_lt_after _).le
  have := whole_pay cut hp (.inl rfl) (.inr (.inl rfl)) ⟨f₁,g,f₂⟩ v
  unfold part
  rw [this]
  ring

end Charges
end TetrominoDeposition.Sh.Upright.Crossing
