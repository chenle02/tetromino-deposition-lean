/-
Le Chen. L:mix-a52. The film of a diagram as a space of records with units,
and the dictionary between its panels and the paths between two ages.
-/
module

public import TetrominoDeposition.Mix.Spread.Tests
public import TetrominoDeposition.Mix.Spread.Shift
public import TetrominoDeposition.Mix.FilmJoined
public import TetrominoDeposition.Mix.PathCost.Scale
public import TetrominoDeposition.Mix.ContenderTarget
import TetrominoDeposition.Mix.GainTests
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure
public import TetrominoDeposition.Shells.CuttingPlanarity.Closure
import TetrominoDeposition.Shells.GainLinks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function

namespace TetrominoDeposition.Mix.Spread

open Ages (Diagram)
open Cell (AxisZ)
open Cell.PhysicalScale (invScale)
open Shells Shells.Diameter
open Shells.PassageAgreement
open Shells.Variables (Scales)
open Graphical (Time regular ring)
open Repeated (launchSpeed span physical_coe physical_le window_ends cost_scale steps_of_path
  confined_seen)

universe v

section Units

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

lemma d_pos : 0 < X.d := Real.sqrt_pos.2 X.pos

/-- The units of a diagram for physical durations: A² sites and A / d launches. -/
def spans (t₀ : ℝ) (E : Scales) (w : ℝ → ℝ) : Spans where
  W := fun t => invScale X.speed (X.α * t) ^ 2
  B := fun t => invScale X.speed (X.α * t) / X.d
  t₀ := t₀ / X.α
  E := E
  v := w

variable {X} {t₀ a b R : ℝ} {E : Scales} {w : ℝ → ℝ}

lemma spans_good (h : (PathCost.ages X t₀ a b R).Physical X.speed) (hE : E.Physical w)
    (ha : E.a = a) (hb : E.b = b) (hR : E.R = R) : (spans X t₀ E w).Good := by
  have hα := X.pos
  have hd := d_pos X
  refine ⟨hE, div_pos (one_pos.trans_le h.t₀_ge) hα,
    fun t ht => div_pos (h.pos _ (mul_pos hα ht)) hd, fun s hs t ht hst => ?_,
    ⟨X.d ^ 2, pow_pos hd 2, fun t => ?_⟩, fun s t hs hst => ?_⟩
  · exact div_le_div_of_nonneg_right
      (h.mono (mul_pos hα hs) (mul_pos hα ht) (mul_le_mul_of_nonneg_left hst hα.le)) hd.le
  · change invScale X.speed (X.α * t) ^ 2 = X.d ^ 2 * (invScale X.speed (X.α * t) / X.d) ^ 2
    rw [div_pow, mul_div_cancel₀ _ (pow_pos hd 2).ne']
  · have h1 : t₀ ≤ X.α * s := (div_le_iff₀' hα).1 hs
    have h2 := h.ratios (X.α * s) (X.α * t) h1 (mul_le_mul_of_nonneg_left hst hα.le)
    rw [mul_div_mul_left _ _ hα.ne'] at h2
    change _ ≤ invScale X.speed (X.α * t) / X.d / (invScale X.speed (X.α * s) / X.d) ∧
      invScale X.speed (X.α * t) / X.d / (invScale X.speed (X.α * s) / X.d) ≤ _ ∧
      invScale X.speed (X.α * t) / X.d / (invScale X.speed (X.α * s) / X.d) ≤ _
    rw [div_div_div_cancel_right₀ hd.ne', show (spans X t₀ E w).E.a = a from ha,
      show (spans X t₀ E w).E.b = b from hb, show (spans X t₀ E w).E.R = R from hR]
    exact h2

lemma spans_at {T A : ℝ} (hT : 0 < T) (h : IsScale X T A) :
    (spans X t₀ E w).W (T / X.α) = A ^ 2 ∧ (spans X t₀ E w).B (T / X.α) = A / X.d := by
  have e : (X.α : ℝ) * (T / X.α) = T := mul_div_cancel₀ _ X.pos.ne'
  have := PathCost.scale_eq hT h
  exact ⟨by change invScale X.speed (X.α * (T / X.α)) ^ 2 = _; rw [e, this],
    by change invScale X.speed (X.α * (T / X.α)) / X.d = _; rw [e, this]⟩

variable (X) in
/-- The film of X, with the units σ. -/
def filmData {σ : Spans} (h : σ.Good) : Data (S × S) where
  law := X.law.prod X.law
  prob := have := X.prob; inferInstance
  read := film X
  meas := film_meas X
  v := launchSpeed X
  S := σ
  good := h
  clocks := have := X.prob; clockLawSupply axisShift X.α S X.law X.N X.B X.clocks
  support := film_support X
  cut := fun Y hY => (cuttingPlanarity Y hY).1

end Units

/-! ### Panels of the film and paths between two ages -/

section Dictionary

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {w : S × S} {p : History} {u τ r t : ℝ}

/-- The cost of a panel in sticky units. -/
lemma panel_cost {Y : AxisZ} (hp : panel u τ Y p) :
    X.d * p.cost (launchSpeed X) = pathCost X (X.α * τ) p.reward := by
  rw [ForceEvent.across_cost hp, ← cost_scale, mul_div_cancel_left₀ _ X.pos.ne']
  change X.d * (launchSpeed X * (u + τ - u) - p.reward) = _
  rw [add_sub_cancel_left]

/-- A panel that ends at the age r and has the sticky length t. -/
lemma panel_ages (hr : 0 ≤ r) (ht : 0 ≤ t) {Y : AxisZ} :
    panel (-((r + t) / X.α)) (t / X.α) Y p ↔
      p.Across Y none (pre (X.physical (r + t))) (pre (X.physical r)) := by
  have h := window_ends (X := X) hr (le_add_of_nonneg_right ht) (p := p) (Y := Y)
  rw [physical_coe (add_nonneg hr ht), add_sub_cancel_left] at h
  exact h

/-- A panel of the film is a path between its two ages. -/
lemma piece_of_panel (hn : regular (X.N w.2)) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hp : panel (-((r + t) / X.α)) (t / X.α) (film X w) p) :
    ∃ m V, Between X r (r + t) m ∧ pieceOn X r m p.start p.finish p.reward V w.2 := by
  have hq := (panel_ages hr ht).1 hp
  obtain ⟨z, q₁, q₂, c₁, c₂, g₁, g₂, -, g₃⟩ :=
    steps_of_path (b := X.B w.2) (u := Cell.stored X.N X.B w.1) hn hq (.inl rfl)
  refine ⟨span (pre (X.physical (r + t))) (pre (X.physical r)), _,
    ⟨fun s hs => ⟨pre_le_pre.2 hs.2.le, post_le_pre.2 hs.1⟩,
    fun s hs => ⟨(post_le_pre.1 hs.2).le, pre_le_pre.1 hs.1⟩⟩,
    z, q₁, q₂, _, _, ⟨c₁, g₁, rfl⟩, ⟨c₂, g₂, rfl⟩, g₃, rfl⟩

/-- The gain of the film from the gain between two ages. -/
lemma gain_of_ages {σ : Spans} {z A H D : ℝ} (hn : regular (X.N w.2)) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : w.2 ∈ gainIn X r (r + t) (sitesNear z (A * σ.W (t / X.α)))
      (sitesNear z (D * σ.W (t / X.α))) (-(H * (X.d * σ.B (t / X.α))))) :
    Gain σ (launchSpeed X) (-((r + t) / X.α)) (t / X.α) z A H D (film X w) := by
  intro i hi y hy
  have hle : r ≤ r + t := le_add_of_nonneg_right ht
  obtain ⟨q, V, hq, hV, hK⟩ := h (Ioc (X.physical r) (X.physical (r + t)))
    ⟨Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩ i hi y hy
  obtain ⟨cs, hs, rfl⟩ := (Ring.Box.segment_ordinary _ _ _ _ _ _ _ _).1 hq
  rw [← window_pre] at hs
  obtain ⟨ds, hv, hw, hf, he⟩ :=
    of_route hn (Cell.stored X.N X.B w.1) (pre_layer _) (pre_le_pre.2 (physical_le hle)) hs
  set p := path (pre (X.physical (r + t))) (X.physical r) i ds
  have hp : p.Across (film X w) none (pre (X.physical (r + t))) (pre (X.physical r)) :=
    ⟨hv, rfl, rfl⟩
  have hp' := (panel_ages (X := X) hr ht).2 hp
  refine ⟨p, hp', rfl, hf, (confined_seen (b := X.B w.2) hn hp _).2 (hw ▸ hV), ?_⟩
  have hc := panel_cost (X := X) hp'
  rw [he, mul_div_cancel₀ _ X.pos.ne'] at hc
  rw [add_sub_cancel_left, ← hc] at hK
  refine le_of_mul_le_mul_left (hK.trans_eq ?_) (d_pos X)
  ring

end Dictionary

end TetrominoDeposition.Mix.Spread
