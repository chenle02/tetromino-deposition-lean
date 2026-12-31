/-
Le Chen. L:mix-shell, a path that visits a far site. In a field with the bounds of L:mix-cost,
the path is cut at its farthest visit. Its cost is at least the shape of the whole
displacement, and also at least the shape of the way out. The error has the logarithm of the
farthest distance. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Shell.CostTests
public import TetrominoDeposition.Mix.Shell.Matches
public import TetrominoDeposition.Mix.Shell.Sizes
import TetrominoDeposition.Shells.Variables.Instant
import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Cell (AxisZ)
open Shells (History Layer Endpoints RegularAxis IsLayer time Cutting)
open Shells.Variables (Band span Box cut_valid cut_site cut_endpoints cost_split on_first
  on_last at_first box_first box_finish instant time_mono)

universe v
variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The sticky cost of a history is √α times its cost in the base. -/
theorem cost_physical (p : History) : historyCost X p =
    X.d * p.cost (Cell.velocity X.law X.N (Cell.marks ∘ X.B) 0) := by
  have hd : 0 < X.d := Real.sqrt_pos.2 X.pos
  have ha : (X.α:ℝ) = X.d * X.d := (Real.mul_self_sqrt X.pos.le).symm
  simp only [historyCost, pathCost, ageBetween, Diagram.speed, zero_div, History.cost,
    History.duration]
  generalize X.drift = r
  rw [ha]
  field_simp
  ring

/-- The factor of the error for the pieces of a path. -/
def pieceFactor (p : ℕ) (t₀ a K C : ℝ) : ℝ := C * ((1 + p / a) ^ p * t₀ ^ a * K)

lemma pieceFactor_ge {A : ℝ → ℝ} {t₀ a K C : ℝ} (g : Grows A t₀ a K) (hC : 1 ≤ C) (p : ℕ) :
    1 ≤ pieceFactor p t₀ a K C := by
  have h1 : (1:ℝ) ≤ (1 + p / a) ^ p := one_le_pow₀ (by
    have := g.exponent
    have : (0:ℝ) ≤ p / a := by positivity
    linarith)
  exact one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_rpow g.first g.exponent.le)) g.const)

variable {X} {A : ℝ → ℝ} {t₀ a K qs lam c R ε C u : ℝ} {p : ℕ} {I : Band} {Y : AxisZ}

/-- The bound for one piece, with the error of the whole path. -/
lemma piece_lower (g : Grows A t₀ a K) (pr : Priced X A t₀ qs lam c R) (hC : 1 ≤ C)
    (hp : 1 ≤ p) (hu : 1 ≤ u) (H : ShellCosts X A t₀ qs lam ε C p I u Y) {l : History}
    (hv : l.Valid Y none) (hi : InShell X I l.first l.last) {h w : ℝ}
    (hh : ageBetween X l.first l.last ≤ h) (hw : min |(l.start:ℝ)| |(l.finish:ℝ)| ≤ w) :
    (1 - ε) * costShape X lam (ageBetween X l.first l.last) ((l.finish:ℝ) - l.start) -
      pieceFactor p t₀ a K C * (A (max h t₀) * (u + Real.log (2 + span I / max 1 h) +
        Real.log (2 + w / A (max (span I) t₀) ^ 2)) ^ p) ≤ historyCost X l := by
  set h' := ageBetween X l.first l.last with e
  have h0 : 0 < h' := mul_pos X.pos (sub_pos.2 hi.2.2)
  have low := H.lower l hv hi
  dsimp only at low
  rw [← e, ← pr.cut _ _ h0, ← neg_sub (l.finish:ℝ), shape_neg X pr.slope h0.le] at low
  refine le_trans (sub_le_sub_left ?_ _) low
  have T0 := (span_pos I).le
  have m0 : 0 ≤ min |(l.start:ℝ)| |(l.finish:ℝ)| := le_min (abs_nonneg _) (abs_nonneg _)
  have w0 := m0.trans hw
  have α1 := g.one _ (le_max_right (span I) t₀)
  have l1 := log_two_add (show 0 ≤ w / A (max (span I) t₀) ^ 2 by positivity)
  have A1 := g.one _ (le_max_right h' t₀)
  have A2 := g.one _ (le_max_right h t₀)
  have key := shorter g hp hh T0 (show 1 ≤ u + Real.log (2 + w / A (max (span I) t₀) ^ 2) by
    linarith)
  have l2 := log_two_add (show 0 ≤ min |(l.start:ℝ)| |(l.finish:ℝ)| /
    A (max (span I) t₀) ^ 2 by positivity)
  have l3 := log_two_add (show 0 ≤ span I / max 1 h' by positivity)
  have e1 : costBudget A t₀ (span I) u 0 h' l.start l.finish ≤
      u + Real.log (2 + w / A (max (span I) t₀) ^ 2) + Real.log (2 + span I / max 1 h') := by
    unfold costBudget
    simp only [sub_zero]
    have : Real.log (2 + min |(l.start:ℝ)| |(l.finish:ℝ)| / A (max (span I) t₀) ^ 2) ≤
        Real.log (2 + w / A (max (span I) t₀) ^ 2) :=
      Real.log_le_log (by positivity) (by gcongr)
    linarith
  have e0 : 0 ≤ costBudget A t₀ (span I) u 0 h' l.start l.finish := by
    unfold costBudget
    simp only [sub_zero]
    linarith
  calc C * A (max h' t₀) * costBudget A t₀ (span I) u 0 h' l.start l.finish ^ p
      ≤ C * A (max h' t₀) * (u + Real.log (2 + w / A (max (span I) t₀) ^ 2) +
        Real.log (2 + span I / max 1 h')) ^ p := by gcongr
    _ = C * (A (max h' t₀) * (u + Real.log (2 + w / A (max (span I) t₀) ^ 2) +
        Real.log (2 + span I / max 1 h')) ^ p) := by ring
    _ ≤ C * _ := mul_le_mul_of_nonneg_left key (by linarith)
    _ = _ := by unfold pieceFactor; ring

/-- With w the farthest site of a path, there is a shape T that the path pays. It is at least the
shape of the displacement and that of every distance up to w less the nearer end. -/
theorem far_lower (hr : RegularAxis Y) (g : Grows A t₀ a K) (pr : Priced X A t₀ qs lam c R)
    (hC : 1 ≤ C) (hp : 1 ≤ p) (hu : 1 ≤ u)
    (H : ShellCosts X A t₀ qs lam ε C p I u Y) {l : History} (hv : l.Valid Y none)
    (hi : InShell X I l.first l.last) {b : Layer} (hb : l.On none b)
    (box : Box l none |(l.site b:ℝ)|) :
    let h := ageBetween X l.first l.last
    let w := |(l.site b:ℝ)|
    ∃ T : ℝ, costShape X lam h ((l.finish:ℝ) - l.start) ≤ T ∧
      (∀ e : ℝ, |e| ≤ w - min |(l.start:ℝ)| |(l.finish:ℝ)| - 2 → costShape X lam h e ≤ T) ∧
      (1 - ε) * T - 2 * pieceFactor p t₀ a K C * (A (max h t₀) *
        (u + Real.log (2 + span I / max 1 h) +
          Real.log (2 + w / A (max (span I) t₀) ^ 2)) ^ p) ≤ historyCost X l := by
  intro h w
  have hc : Cutting Y := (Shells.cuttingPlanarity Y hr).1
  have h0 : 0 < h := mul_pos X.pos (sub_pos.2 hi.2.2)
  have w0 : 0 ≤ w := abs_nonneg _
  have x1 : |(l.start:ℝ)| ≤ w := box_first hv box
  have y1 : |(l.finish:ℝ)| ≤ w := box_finish hv box
  have P1 := pieceFactor_ge g hC p
  have A2 := g.one _ (le_max_right h t₀)
  have α1 := g.one _ (le_max_right (span I) t₀)
  have l1 := log_two_add (show 0 ≤ w / A (max (span I) t₀) ^ 2 by positivity)
  have l3 := log_two_add (show 0 ≤ span I / max 1 h by
    have := span_pos I
    positivity)
  set E := A (max h t₀) * (u + Real.log (2 + span I / max 1 h) +
    Real.log (2 + w / A (max (span I) t₀) ^ 2)) ^ p with hE
  have E0 : 0 ≤ E := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have PE : 0 ≤ pieceFactor p t₀ a K C * E := mul_nonneg (by linarith) E0
  have hv' := time_mono hb.2.1
  have hv'' := time_mono hb.2.2
  -- the whole path serves when the visit is at one end
  have whole (far : ∀ e : ℝ, |e| ≤ w - min |(l.start:ℝ)| |(l.finish:ℝ)| - 2 →
      |e| ≤ |(l.finish:ℝ) - l.start|) :
      ∃ T : ℝ, costShape X lam h ((l.finish:ℝ) - l.start) ≤ T ∧
        (∀ e : ℝ, |e| ≤ w - min |(l.start:ℝ)| |(l.finish:ℝ)| - 2 → costShape X lam h e ≤ T) ∧
        (1 - ε) * T - 2 * pieceFactor p t₀ a K C * (A (max h t₀) *
          (u + Real.log (2 + span I / max 1 h) +
            Real.log (2 + w / A (max (span I) t₀) ^ 2)) ^ p) ≤ historyCost X l := by
    refine ⟨_, le_rfl, fun e he => shape_mono X pr.slope h0.le (far e he), ?_⟩
    have := piece_lower g pr hC hp hu H hv hi (h := h) le_rfl (min_le_of_left_le x1)
    rw [← hE] at this ⊢
    linarith
  have cut₁ := cut_valid hc hv (on_first hv) hb hb.2.1
  have cut₂ := cut_valid hc hv hb (on_last hv) hb.2.2
  have fin₁ : (l.restrict l.first b).finish = l.site b :=
    cut_site hc hv (on_first hv) hb ⟨hb.2.1, le_rfl⟩
  have fin₂ : (l.restrict b l.last).finish = l.finish :=
    cut_site hc hv hb (on_last hv) ⟨hb.2.2, le_rfl⟩
  have st₁ : (l.restrict l.first b).start = l.start := at_first hv
  have st₂ : (l.restrict b l.last).start = l.site b := rfl
  rcases hv'.eq_or_lt with h1 | h1
  · have := (instant cut₁ h1 0).1
    rw [fin₁, st₁] at this
    refine whole fun e he => he.trans ?_
    have h2 := abs_sub_abs_le_abs_sub (l.site b:ℝ) l.start
    have h3 := abs_sub_abs_le_abs_sub (l.start:ℝ) l.finish
    rw [abs_sub_comm (l.start:ℝ)] at h3
    rcases min_choice |(l.start:ℝ)| |(l.finish:ℝ)| with h4 | h4 <;> rw [h4] <;>
      linarith [abs_nonneg ((l.finish:ℝ) - l.start)]
  rcases hv''.eq_or_lt with h2 | h2
  · have := (instant cut₂ h2 0).1
    rw [fin₂, st₂, abs_sub_comm] at this
    refine whole fun e he => he.trans ?_
    have h2 := abs_sub_abs_le_abs_sub (l.site b:ℝ) l.finish
    have h3 := abs_sub_abs_le_abs_sub (l.finish:ℝ) l.start
    rcases min_choice |(l.start:ℝ)| |(l.finish:ℝ)| with h4 | h4 <;> rw [h4] <;>
      linarith [abs_nonneg ((l.finish:ℝ) - l.start)]
  -- the visit is inside
  have hα := X.pos
  set h₁ := ageBetween X l.first b with e₁
  set h₂ := ageBetween X b l.last with e₂
  have p₁ : 0 < h₁ := mul_pos hα (sub_pos.2 h1)
  have p₂ : 0 < h₂ := mul_pos hα (sub_pos.2 h2)
  have sum : h = h₁ + h₂ := by
    change ageBetween X l.first l.last = _
    rw [e₁, e₂]
    unfold ageBetween
    ring
  have i₁ : InShell X I l.first b :=
    ⟨hi.1, (mul_le_mul_of_nonneg_left hv'' hα.le).trans hi.2.1, h1⟩
  have i₂ : InShell X I b l.last :=
    ⟨hi.1.trans (mul_le_mul_of_nonneg_left hv' hα.le), hi.2.1, h2⟩
  have b₁ := piece_lower g pr hC hp hu H cut₁ i₁ (h := h) (w := w)
    (show h₁ ≤ h by linarith) (by rw [st₁]; exact min_le_of_left_le x1)
  have b₂ := piece_lower g pr hC hp hu H cut₂ i₂ (h := h) (w := w)
    (show h₂ ≤ h by linarith) (by rw [st₂]; exact min_le_left _ _)
  rw [fin₁, st₁, ← hE] at b₁
  rw [fin₂, st₂, ← hE] at b₂
  change (1 - ε) * costShape X lam h₁ _ - _ ≤ _ at b₁
  change (1 - ε) * costShape X lam h₂ _ - _ ≤ _ at b₂
  have n₁ := shape_nonneg X ((l.site b:ℝ) - l.start) pr.slope p₁.le
  have n₂ := shape_nonneg X ((l.finish:ℝ) - l.site b) pr.slope p₂.le
  refine ⟨costShape X lam h₁ ((l.site b:ℝ) - l.start) +
    costShape X lam h₂ ((l.finish:ℝ) - l.site b), ?_, fun e he => ?_, ?_⟩
  · have := shape_add X (x := (l.site b:ℝ) - l.start) (y := (l.finish:ℝ) - l.site b)
      pr.slope p₁.le p₂.le
    rwa [← sum, show (l.site b:ℝ) - l.start + (l.finish - l.site b) = l.finish - l.start by ring]
      at this
  · rcases min_choice |(l.start:ℝ)| |(l.finish:ℝ)| with h4 | h4 <;> rw [h4] at he
    · have h3 := abs_sub_abs_le_abs_sub (l.site b:ℝ) l.start
      have := (shape_anti X e pr.slope p₁.le (show h₁ ≤ h by linarith)).trans
        (shape_mono X pr.slope p₁.le (show |e| ≤ |(l.site b:ℝ) - l.start| by linarith))
      linarith
    · have h3 := abs_sub_abs_le_abs_sub (l.site b:ℝ) l.finish
      rw [abs_sub_comm (l.site b:ℝ) l.finish] at h3
      have := (shape_anti X e pr.slope p₂.le (show h₂ ≤ h by linarith)).trans
        (shape_mono X pr.slope p₂.le (show |e| ≤ |(l.finish:ℝ) - l.site b| by linarith))
      linarith
  · have cs : historyCost X l = historyCost X (l.restrict l.first b) +
        historyCost X (l.restrict b l.last) := by
      rw [cost_physical, cost_physical, cost_physical, cost_split hc hv hb, mul_add]
    rw [cs]
    linarith

end TetrominoDeposition.Mix.Shell
