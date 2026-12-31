/-
Le Chen. Proof of L:mix-meet, first part: after one extreme winner is
revealed, a path that avoids it over n panels of sticky length r, starts each panel near it
and costs little has probability at most exp(-c n). The constants come from L:mix-a53 and are
common to all fractions 0 < α ≤ 1. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MeetTarget
public import TetrominoDeposition.Shells.Selected.PanelExposure
public import TetrominoDeposition.Shells.Selected.PanelCompare
import TetrominoDeposition.Shells.Selected.PanelMoment
import TetrominoDeposition.Shells.Selected.Expose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Meet

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Selected
open Shells.Diameter (Data Region)

universe v

/-- Data of the fixed-fraction development on the film of X. Its scale belongs to one fraction and
is never used here. -/
structure OnFilm {S : Type v} [MeasurableSpace S] (X : Diagram S) (D : Data (S × S)) : Prop where
  law : D.law = X.law.prod X.law
  read : D.read = film X
  speed : D.v = Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0

section OneDiagram

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {D : Data (S × S)}

lemma OnFilm.law_eq (h : OnFilm X D) : D.μ = filmLaw X := by
  rw [Data.μ, h.law, h.read, filmLaw]

/-- A winner of the film can be revealed. -/
lemma OnFilm.exposure (h : OnFilm X D) : Exposure D.μ D.v := by
  have := X.prob
  have hg := Cell.stored_meas X.clocks
  have hμ : (X.law.map (Cell.stored X.N X.B)).prod (X.law.map (Cell.stored X.N X.B)) = D.μ := by
    rw [h.law_eq]
    exact Measure.map_prod_map X.law X.law hg hg
  rw [← hμ]
  exact Selected.exposure X.clocks D.cut D.v

/-- Successive panels read disjoint slabs. -/
lemma panels_indep (D : Data (S × S)) {n : ℕ} {r : ℝ} (hr : 0 < r) (a : ℝ)
    {L : Fin n → AxisZ → ℝ} (hm : ∀ i, Measurable (L i))
    (hl : ∀ i, (Region.mk (a+i.val*r) (a+i.val*r+r) univ).Local (L i)) :
    iIndepFun L D.μ := by
  let R (i : Fin n) := Region.mk (a+i.val*r) (a+i.val*r+r) univ
  have hle (i j : Fin n) (h : i < j) : (R i).hi ≤ (R j).lo := by
    dsimp only [R]
    rw [add_assoc, ← add_one_mul, ← Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hr.le)
  refine D.clocks.separate _ R (fun _ => lt_add_of_pos_right _ hr) ?_ L hm hl
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Or.inl (hle i j h)
  · exact Or.inr (Or.inl (hle j i h))

end OneDiagram

/-- **The loss over n panels**, with one pair of constants and one first age for all fractions. The
physical length of a panel is r / α, and a tolerance A of the book is A / d. -/
theorem panel_miss (hl : UniformLoss.{v}) :
    ∃ c d r₀ : ℝ, 0 < c ∧ 0 < d ∧ 1 ≤ r₀ ∧
      ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (D : Data (S × S)), OnFilm X D →
        ∀ r A : ℝ, r₀ ≤ r → IsScale X r A →
          ∀ n : ℕ, 0 < n → ∀ T a : ℝ, 0 < T → 0 ≤ a → a + n * (r / X.α) ≤ T →
            ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (offer : Fin m → ℝ) (right : Bool),
              D.law.real {ω | Miss D.v T a (r / X.α) n (d * A ^ 2) (c * n * (A / X.d)) site offer
                right (D.read ω)} ≤ Real.exp (-c * n) := by
  obtain ⟨k, _, d, rate, r₀, hk, _, hd, hrate, hr₀, hh⟩ := hl
  have hq : 0 < 1 + rate := by positivity
  refine ⟨k / (1 + rate), d / 2, r₀, div_pos hk hq, half_pos hd, hr₀, ?_⟩
  intro S _ X D hD r A hr hA n hn T a hT ha hu m hm site offer right
  have hr' : 0 < r / X.α := div_pos (zero_lt_one.trans_le (hr₀.trans hr)) X.pos
  have hdp : 0 < X.d := Real.sqrt_pos.2 X.pos
  have hA0 : 0 < A := zero_lt_one.trans_le hA.1
  have hB : 0 < A / X.d := div_pos hA0 hdp
  refine panel_exposure D hD.exposure hr' hn hT ha hu hm (Real.exp_pos _).le ?_
  intro b E hE
  have hj (i : Fin n) : Short (siteWindow (b i) (d / 2 * A ^ 2)) (d * A ^ 2) := by
    rw [show d * A ^ 2 = 2 * (d / 2 * A ^ 2) by ring]
    exact panel_short _ (by positivity)
  choose L hL using fun i : Fin n =>
    (hh S X r A hr hA).2 (a + i.val * (r / X.α)) (by positivity) _ (hj i)
  have hi := panels_indep D hr' a (fun i => (hL i).1) (fun i => (hL i).2.1)
  have he (i : Fin n) (Y : AxisZ) :
      -rate * L i Y / (A / X.d) = -rate * (X.d * L i Y) / A := by
    rw [div_div_eq_mul_div]
    ring
  have hb := panel_moment (P := D.μ) (n := n) hB hrate (mul_div_cancel₀ k hq.ne')
    (fun i => (hL i).1) hi (fun i => by
      simp only [he, hD.law_eq]
      exact (hL i).2.2.2)
  have hs : ∀ᵐ ω ∂D.law, ∀ i, LeastCost
      (panelPaths a (r / X.α) (d / 2 * A ^ 2) b i (D.read ω)) D.v ↑(L i (D.read ω)) := by
    rw [hD.law, hD.read, hD.speed]
    exact ae_all_iff.mpr fun i => (hL i).2.2.1
  rw [D.transport hE.1]
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply D.meas.aemeasurable _)
  filter_upwards [D.support, hs] with ω hω h₁ hE'
  obtain ⟨p, hp⟩ := (hE.2 _ hω.1).mp hE'
  exact panel_compare (D.cut _ hω.1) hr' hn hp (L := fun i => L i (D.read ω)) h₁

end TetrominoDeposition.Mix.Meet
