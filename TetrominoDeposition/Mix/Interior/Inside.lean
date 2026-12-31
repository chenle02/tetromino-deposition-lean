/-
Le Chen. Proof of L:mix-a59: the exits from the cylinder at any start,
and the sum over the pieces. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.InsideTarget
public import TetrominoDeposition.Mix.Interior.ExitLow
public import TetrominoDeposition.Mix.Interior.Slice
import TetrominoDeposition.Mix.Interior.Bands
import TetrominoDeposition.Mix.Interior.FailSlide
import TetrominoDeposition.Shells.Interior.CylGrid
import TetrominoDeposition.Shells.Interior.CylPriced
import TetrominoDeposition.Shells.Interior.CylRead
import TetrominoDeposition.Shells.Interior.CylTogether
import TetrominoDeposition.Shells.Interior.CylTotal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Interior

open Ages (Diagram)
open Cell (AxisZ)
open Shells
open Shells.Diameter (slab)
open Shells.Interior
open Shells.PanelShift

universe v

section Exit

variable {X Y : AxisZ} {a b l t r y W w : ℝ} {n : ℕ}

lemma exit_sub (hf : Follows b l r X Y) (h : ExitPiece b l y W w X) :
    ExitPiece (b+r) l y W w Y := by
  intro q hq hi hj
  have hq' := carry_slab hf.back hq
  rw [add_neg_cancel_right] at hq'
  obtain ⟨p, ⟨hp, hc⟩, hx, hy, hz⟩ := h _ hq' hi (by rw [carry_finish]; exact hj)
  rw [carry_finish] at hy
  rw [carry_reward] at hz
  exact ⟨carry r p, ⟨carry_slab hf hp, confined_carry hc⟩, hx, by rw [carry_finish]; exact hy,
    by rw [carry_reward]; exact hz⟩

lemma exits_sub (hl : 0 ≤ l) (hn : n * l = t) (hf : Follows a t r X Y)
    (h : ∀ i : Fin n, ExitPiece (edge a l i) l y W w X) :
    ∀ i : Fin n, ExitPiece (edge (a+r) l i) l y W w Y := by
  intro i
  obtain ⟨h1, h2⟩ := edge_range (a := a) hl hn i
  have h3 : Follows (edge a l i) l r X Y := fun s hs z => hf s ⟨h1.trans hs.1, hs.2.trans h2⟩ z
  have h4 := exit_sub h3 (h i)
  rwa [show edge a l i + r = edge (a+r) l i by unfold edge; ring] at h4

lemma exits_iff (hl : 0 ≤ l) (hn : n * l = t) (hf : Follows a t r X Y) :
    (¬ ∀ i : Fin n, ExitPiece (edge a l i) l y W w X) ↔
      ¬ ∀ i : Fin n, ExitPiece (edge (a+r) l i) l y W w Y := by
  refine not_congr ⟨exits_sub hl hn hf, fun h => ?_⟩
  have := exits_sub hl hn hf.back h
  rwa [add_neg_cancel_right] at this

lemma exit_visible : Diameter.Visible (id : AxisZ → AxisZ) (fun Y => ExitPiece b l y W w Y) := by
  have H : Diameter.Visible (id : AxisZ → AxisZ) (fun Y => ¬ ∃ q : History,
      q.Across (id Y) none (before b) (after (b+l)) ∧
        ((q.start ∈ siteWindow y w ∧ q.finish ∈ siteWindow y w) ∧
          ¬ ∃ p, InBand (before b) (after (b+l)) (siteWindow y W) (id Y) p ∧
            (p.start = q.start ∧ p.finish = q.finish ∧ (q.reward:ℝ) ≤ p.reward))) := by
    refine Diameter.Visible.neg (Diameter.Visible.path measurable_id fun q hq =>
      Diameter.Visible.and (Diameter.Visible.of_meas ?_)
        (Diameter.Visible.neg (cyl_visible measurable_id fun p hp =>
          Diameter.Visible.of_meas ?_)))
    · have h1 : MeasurableSet {Y | (q Y).start ∈ siteWindow y w} :=
        hq.start (Set.to_countable (siteWindow y w)).measurableSet
      have h2 : MeasurableSet {Y | (q Y).finish ∈ siteWindow y w} :=
        hq.finish (Set.to_countable (siteWindow y w)).measurableSet
      exact h1.inter h2
    · exact (measurableSet_eq_fun hp.start hq.start).inter
        ((measurableSet_eq_fun hp.finish hq.finish).inter (measurableSet_le hq.reward hp.reward))
  refine H.congr fun Y _ => ⟨fun h q hq hi hj => ?_, fun h => ?_⟩
  · by_contra hn
    refine h ⟨q, hq, ⟨hi, hj⟩, ?_⟩
    rintro ⟨p, hp, hx, hy, hz⟩
    exact hn ⟨p, hp, hx, hy, by exact_mod_cast hz⟩
  · rintro ⟨q, hq, ⟨hi, hj⟩, hn⟩
    obtain ⟨p, hp, hx, hy, hz⟩ := h q hq hi hj
    exact hn ⟨p, hp, hx, hy, by exact_mod_cast hz⟩

lemma exits_reads : ∃ E, Reads (fun Y => ¬ ∀ i : Fin n, ExitPiece (edge a l i) l y W w Y) E :=
  Diameter.Visible.neg (Diameter.Visible.all fun _ => exit_visible)

end Exit

/-- **L:mix-a59.** -/
theorem insideSupply : InsideSupply.{v} := by
  intro hs hr _ hl hc ho hw hclose D d β ξ H hd hD hβ hξ hH
  obtain ⟨n₀, hn₀, hexit⟩ := exit_low hs hr hl hc hd hD (show 0 < ξ / 4 by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 / β)
  obtain ⟨n, hn, hn', hβn⟩ : ∃ n : ℕ, n₀ ≤ n ∧ 0 < n ∧ 2 / β < n :=
    ⟨max n₀ n₁, le_max_left _ _, hn₀.trans (le_max_left _ _),
      hn₁.trans_le (by exact_mod_cast le_max_right n₀ n₁)⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  obtain ⟨t₁, ht₁, hexit⟩ := hexit n hn
  have hK : 1 ≤ max 1 ((D-d) * n) := le_max_left _ _
  obtain ⟨η, ρ, t₂, hη, hρ, hρH, ht₂, hslice⟩ := slice_low hs hr ho hw hclose hK
    (show 0 < ξ / (4 * n) by positivity) hH
  obtain ⟨_, -, hpart⟩ := part_scale hs hr
  obtain ⟨t₃, ht₃, hpart⟩ := hpart n hn1
  refine ⟨η / n, max t₁ (max (n * t₂) t₃), by positivity, ht₁.trans (le_max_left _ _),
    fun S _ X t A ht hA a y m ends => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 ht
  obtain ⟨h2, h3⟩ := max_le_iff.1 h2
  obtain ⟨F⟩ := film_data X
  have hα : (0:ℝ) < X.α := X.pos
  have hd0 : 0 < X.d := Real.sqrt_pos.2 X.pos
  have ht0 : 0 < t := by linarith
  have hT : 0 < t / X.α := div_pos ht0 hα
  have hlT : 0 < t / X.α / n := div_pos hT hn0
  have hlen : n * (t / X.α / n) = t / X.α := mul_div_cancel₀ _ hn0.ne'
  obtain ⟨A', hA', k1, k2, -⟩ := hpart S X t A h3 hA
  have hA0 : 0 < A := by linarith [hA.1]
  have hA0' : 0 < A' := by linarith [hA'.1]
  have hAA : A' ≤ A := scale_grows (div_pos ht0 hn0).le (div_le_self ht0.le hn1) hA' hA
  have hb : 2 * (t / X.α / n) < β * (t / X.α) := by
    have hu := (div_lt_iff₀ hβ.1).1 hβn
    rw [← mul_div_assoc, div_lt_iff₀ hn0]
    linarith only [mul_lt_mul_of_pos_right hu hT]
  have hsum : ξ / 4 + n * (3 * (ξ / (4 * n))) ≤ ξ := by
    apply le_of_eq
    field_simp
    ring
  rw [← F.law_eq]
  refine cyl_priced F.data (mul_pos hβ.1 hT) hξ.le fun r => ?_
  refine cyl_total F.data (h := ρ * A' ^ 2) hlT hlen hn' hb ?_ hsum ?_ fun i => ?_
  · exact mul_le_mul hρH (pow_le_pow_left₀ hA0'.le hAA 2) (sq_nonneg _) hH.le
  · have e := event_shift F (t := t / X.α) (fun s Z => ¬ ∀ i : Fin n,
      ExitPiece (edge s (t / X.α / n) i) (t / X.α / n) y (D * A ^ 2) ((D-d) * A ^ 2) Z)
      (fun _ _ _ _ hF => exits_iff hlT.le hlen hF) a exits_reads
    rw [F.law, F.read]
    exact e.trans_le (hexit S X F t A h1 hA y)
  · have e1 : t / n / X.α = t / X.α / n := div_right_comm _ _ _
    have key := hslice S X F (t / n) A' ((le_div_iff₀' hn0).2 h2) hA' a (t / X.α)
      (edge a (t / X.α / n) i) (by rw [e1]; exact edge_slice a hlT hlen i) y (D * A ^ 2)
      ((D-d) * A ^ 2) (η / n * (A / X.d)) ?_ ?_ m ends r
    · rwa [e1] at key
    · calc (D-d) * A ^ 2 ≤ (D-d) * (n * A' ^ 2) :=
            mul_le_mul_of_nonneg_left k1 (by linarith)
        _ = (D-d) * n * A' ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    · calc η / n * (A / X.d) ≤ η / n * (n * A' / X.d) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right k2 hd0.le) (by positivity)
        _ = η * (A' / X.d) := by field_simp

end TetrominoDeposition.Mix.Interior
