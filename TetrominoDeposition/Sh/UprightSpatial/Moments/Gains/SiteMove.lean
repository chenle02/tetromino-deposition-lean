/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/SiteMove.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
open IntegerContacts (continuation SamePrefix)

/-- Charge site i separately, even when the contact occurs elsewhere. -/
def atSite (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) : Prop :=
  contact x t s n a h ∧ ((optimum x t n a - h : ℝ) : WithBot ℝ) ≤ total x t s n a i

def siteWeight (x : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) (i : ℤ) : ℝ≥0∞ :=
  {z | atSite z t s n a h i}.indicator (fun _ => (1 : ℝ≥0∞)) x

lemma site_mono (x : Counts) (t s : Time) (n : ℕ) (a i : ℤ) {h H : ℝ} (hH : h ≤ H) :
    siteWeight x t s n a h i ≤ siteWeight x t s n a H i := by
  unfold siteWeight
  by_cases h₁ : x ∈ {z | atSite z t s n a h i}
  · have h₂ : x ∈ {z | atSite z t s n a H i} :=
      ⟨IntegerContacts.Contact.mono h₁.1 hH,
        (WithBot.coe_le_coe.mpr (sub_le_sub_left hH _)).trans h₁.2⟩
    rw [indicator_of_mem h₁, indicator_of_mem h₂]
  · rw [indicator_of_notMem h₁]
    exact bot_le

/-- The optimum costs at most d and the total at i costs at most d.
Both comparisons use the same record as the enlarged contact. -/
lemma site_move (hp : PathMaxima) (hs : ScoreMaxima)
    {x y : Counts} (hx : good x) (hy : good y) {s t : Time}
    (e : SamePrefix x y s t) (hst : s ≤ t) {h d H : ℝ}
    (hd : ∀ j, |continuation y s j - continuation x s j| ≤ d)
    (hH : h + 2 * d ≤ H) {n : ℕ} {a i : ℤ} (hz : atSite x t s n a h i) :
    atSite y t s n a H i := by
  refine ⟨e.contact hp hs hx hy hd hH le_rfl hst hz.1, ?_⟩
  have hφ := e.continuation_abs hp hs hx hy hd hst le_rfl
  have up : optimum y t n a ≤ optimum x t n a + d := by
    change max (continuation y t 0) ((a : ℝ)/4 + continuation y t n) ≤
      max (continuation x t 0) ((a : ℝ)/4 + continuation x t n) + d
    have h₀ := le_max_left (continuation x t 0) ((a : ℝ)/4 + continuation x t n)
    have h₁ := le_max_right (continuation x t 0) ((a : ℝ)/4 + continuation x t n)
    exact max_le (by linarith only [h₀, (abs_le.mp (hφ 0)).2])
      (by linarith only [h₁, (abs_le.mp (hφ n)).2])
  have hi : total x t s n a i ≤ total y t s n a i + (d : WithBot ℝ) :=
    e.total_le (d := d) (fun j => by linarith only [(abs_le.mp (hd j)).1])
      [(0,0)] [(n,(a:ℝ)/4)] 0 i
  have hh := add_le_add_left (hz.2.trans hi) ((-d : ℝ) : WithBot ℝ)
  rw [← WithBot.coe_add, add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero,
    add_zero] at hh
  refine le_trans ?_ hh
  exact WithBot.coe_le_coe.mpr (by linarith only [up, hH])

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
