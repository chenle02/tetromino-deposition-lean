/-
Le Chen. Proof: paths, sites, values and strips on a sticky interval in
the units of the physical clock. At the scale A the sticky value is d times the physical
value, and displacements are compared with A² on both clocks. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ExcessMoment
public import TetrominoDeposition.Mix.ExcessTarget
public import TetrominoDeposition.Cell.PhysicalConfinementTarget
public import TetrominoDeposition.Cell.PhysicalConfinement.PieceTest
import TetrominoDeposition.Ages.SlabCut
import TetrominoDeposition.Ages.SlabScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Mix.Drop

open Graphical Cell
open Ages (Diagram)
open Excess (flatSpeed physical_coe alpha_eq)
open Cell.PhysicalConfinement (Budget Speed)

variable {S : Type*} [MeasurableSpace S] (X : Diagram S) {t A : ℝ} {w r : Time} {ω : S}
  {cs : List ℤ} {x y q p : ℤ} {f : Bool}

lemma physical_start (w : Time) : X.physical (X.α * w) = w := by
  rw [Diagram.physical, mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]

lemma start_nonneg (w : Time) : 0 ≤ (X.α : ℝ) * w := mul_nonneg X.pos.le w.coe_nonneg

lemma physical_stop (ht : 0 ≤ t) (w : Time) :
    X.physical (X.α * w + t) = w + X.physical t := by
  rw [X.physical_add (start_nonneg X w) ht, physical_start]

lemma alpha_physical (ht : 0 ≤ t) : (X.α : ℝ) * X.physical t = t := by
  rw [physical_coe X ht, mul_div_cancel₀ _ X.pos.ne']

lemma path_iff (ht : 0 ≤ t) : pathOn X (X.α * w) t ω cs x y q ↔
    Route (X.N ω) (marks (X.B ω)) w y (Ioc w (w + X.physical t)) cs x q := by
  rw [pathOn, physical_start, physical_stop X ht]

lemma value_eq (ht : 0 ≤ t) (A : ℝ) (q : ℤ) :
    pathValue X t A q = X.d * (((q:ℝ) - (X.physical t : ℝ) * flatSpeed X) / A) := by
  have hd := X.d_pos.ne'
  rw [pathValue, physical_coe X ht, alpha_eq, Diagram.speed, zero_div, flatSpeed]
  field_simp
  ring

/-- The sticky backward age of a physical cut. -/
def ageOf (w T r : Time) : ℝ := X.α * modBackAge w T r

lemma age_mem (ht : 0 ≤ t) (hr : r ∈ Icc w (w + X.physical t)) :
    ageOf X w (X.physical t) r ∈ Icc 0 t := by
  have h₁ : (w:ℝ) ≤ r := by exact_mod_cast hr.1
  have h₂ : (r:ℝ) ≤ w + X.physical t := by exact_mod_cast hr.2
  have h₃ := alpha_physical X ht
  unfold ageOf modBackAge
  push_cast
  constructor
  · exact mul_nonneg X.pos.le (by linarith)
  · calc _ ≤ (X.α : ℝ) * X.physical t := mul_le_mul_of_nonneg_left (by linarith) X.pos.le
      _ = t := h₃

lemma site_iff (ht : 0 ≤ t) :
    siteOn X (X.α * w) t ω cs x y q (ageOf X w (X.physical t) r) f p ↔
      modCutPos (X.N ω) (marks (X.B ω)) w (w + X.physical t) cs x y q r f p := by
  have h : (X.α : ℝ) * w + t - ageOf X w (X.physical t) r = X.α * r := by
    have h₃ := alpha_physical X ht
    unfold ageOf modBackAge
    push_cast
    linear_combination -h₃
  rw [siteOn, h, physical_start, physical_start, physical_stop X ht]

/-- Each sticky age is the age of a physical cut. -/
lemma age_exists {l : ℝ} (ht : 0 ≤ t) (hl : l ∈ Icc 0 t) (w : Time) :
    ∃ r ∈ Icc w (w + X.physical t), ageOf X w (X.physical t) r = l := by
  have h₀ : 0 ≤ t - l := sub_nonneg.2 hl.2
  refine ⟨w + X.physical (t - l), ⟨le_self_add, add_le_add_right
    (PathBins.physical_mono X (sub_le_self _ hl.1)) _⟩, ?_⟩
  have h₁ := alpha_physical X ht
  have h₂ := alpha_physical X h₀
  unfold ageOf modBackAge
  push_cast
  linear_combination h₁ - h₂

lemma strip_iff (ht : 0 < t) {ζ z : ℝ} :
    inMovingStrip X (X.α * w) t A ζ z ω cs x y q ↔
      inPhysicalStrip (X.N ω) (marks (X.B ω)) w (X.physical t) z A ζ cs x y q := by
  have hα := X.pos
  have hline (r : Time) : ageOf X w (X.physical t) r * A ^ 2 / t =
      modBackAge w (X.physical t) r * A ^ 2 / (X.physical t : ℝ) := by
    rw [ageOf, physical_coe X ht.le]
    field_simp
  constructor
  · intro h r f p hr hp
    rw [← hline]
    exact h _ (age_mem X ht.le hr) f p ((site_iff X ht.le).2 hp)
  · intro h l hl f p hp
    obtain ⟨r, hr, rfl⟩ := age_exists X ht.le hl w
    rw [hline]
    exact h r f p hr ((site_iff X ht.le).1 hp)

/-- The best value in the strip, on both clocks. -/
lemma strip_greatest (ht : 0 < t) {ζ z M Y : ℝ}
    (h : IsGreatest (stripValues X (X.α * w) t A ζ M z ω) Y) :
    IsGreatest (physicalStripValues (X.N ω) (marks (X.B ω)) w (X.physical t) z (flatSpeed X) A ζ
      (M / X.d)) (Y / X.d) := by
  have hd := X.d_pos
  have hv (q : ℤ) : ((q:ℝ) - (X.physical t : ℝ) * flatSpeed X) / A =
      pathValue X t A q / X.d := by
    rw [value_eq X ht.le, mul_div_cancel_left₀ _ hd.ne']
  constructor
  · rcases h.1 with h₁ | ⟨x, y, q, cs, hr, hs, h₁⟩
    · exact .inl (by rw [h₁, neg_div])
    · exact .inr ⟨x, y, q, cs, (path_iff X ht.le).1 hr, (strip_iff X ht).1 hs, by rw [h₁, hv]⟩
  · rintro u (h₁ | ⟨x, y, q, cs, hr, hs, h₁⟩)
    · rw [h₁, ← neg_div]
      exact div_le_div_of_nonneg_right (h.2 (.inl rfl)) hd.le
    · rw [h₁, hv]
      exact div_le_div_of_nonneg_right
        (h.2 (.inr ⟨x, y, q, cs, (path_iff X ht.le).2 hr, (strip_iff X ht).2 hs, rfl⟩)) hd.le

/-- The price of the range, on both clocks. -/
lemma range_le (ht : 0 ≤ t) {τ z H : ℝ}
    (h : ∀ (cs : List ℤ) (x y q : ℤ), pathOn X (X.α * w) t ω cs x y q → |(y:ℝ) - z| ≤ A ^ 2 →
      ∀ l ∈ Icc 0 t, ∀ (b : Bool) (p : ℤ), siteOn X (X.α * w) t ω cs x y q l b p →
        pathValue X t A q + τ * (|(p:ℝ) - y| / A ^ 2) ≤ H) :
    ∀ u ∈ modObjSet (X.N ω) (marks (X.B ω)) w (X.physical t) (flatSpeed X) A (τ / X.d) z,
      u ≤ H / X.d := by
  have hd := X.d_pos
  rintro u ⟨x, y, q, cs, r, f, p, hr, hy, hrt, hp, rfl⟩
  have h₁ := h cs x y q ((path_iff X ht).2 hr) hy _ (age_mem X ht hrt) f p ((site_iff X ht).2 hp)
  rw [value_eq X ht] at h₁
  rw [le_div_iff₀ hd]
  calc _ = _ := by field_simp
    _ ≤ H := h₁

/-- The excess event of L:mix-n-39 as a test for one interval that starts at a physical time. -/
lemma speed_budget {M D ξ ε z : ℝ} (ht : 0 ≤ t) (hA : 0 < A) (w : Time)
    (h : X.law.real (excessOn X (X.α * w) t A M D ξ z) ≤ ε) :
    Budget X.law ε fun ω =>
      Speed (X.N ω) (X.B ω) w (X.physical t) z (flatSpeed X) A (M / X.d) D ξ := by
  have := X.prob
  have hd := X.d_pos
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h
  filter_upwards [search_event X.clocks.1] with ω hω hbad
  by_contra hno
  refine hbad fun x y q hq hy hu => not_lt.1 fun hx => hno ?_
  have hst : (X.slab (X.α * w) t).val.1 = w := by rw [X.slab_start, physical_start]
  have hen : (X.slab (X.α * w) t).val.2 = w + X.physical t := by
    rw [X.slab_finish (start_nonneg X w) ht, physical_stop X ht]
  have hle : (w : Time) ≤ w + X.physical t := le_self_add
  have hb := best_weight hω.1 hle hq
  obtain ⟨k, hk, -⟩ := optimal_weight hω.1 hle
    (fun h₀ => by rw [h₀] at hb; exact absurd hb (by simp))
  have hqk : (q:ℝ) ≤ k := by
    rw [hk] at hb
    exact_mod_cast hb
  refine ⟨x, y, X.d * k - X.drift * t, ⟨k, ?_, by ring⟩, hy, ?_, ?_⟩
  · rw [hst, hen]
    exact hk
  · have h₁ := value_eq X ht 1 k
    rw [pathValue, div_one, div_one] at h₁
    rw [h₁]
    have h₂ : -(M / X.d) * A ≤ (k:ℝ) - X.physical t * flatSpeed X := by
      refine ((le_div_iff₀ hA).1 hu).trans ?_
      linarith
    calc -(M * A) = X.d * (-(M / X.d) * A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hd.le
  · exact (lt_div_iff₀ (by positivity)).1 hx

end TetrominoDeposition.Mix.Drop
