/-
Le Chen. T:goe-flat: the target. One event of P:tt-cost serves all cuts and sites, and
the constants do not depend on n, the time origin, the centre and u. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.LatticeTarget
import TetrominoDeposition.Goe.LatticeCost
import TetrominoDeposition.Goe.CompactSlab
import TetrominoDeposition.Goe.ConstantsSpeed
import TetrominoDeposition.Shells.LineInput.Closure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Goe

open Shells
open Shells.Variables

universe u

lemma UpperBounds.mono {X : Cell.AxisZ} {c n a T η M z A A' b : ℝ} (hA : A ≤ A')
    (h : UpperBounds X c n a T η M z A b) : UpperBounds X c n a T η M z A' b :=
  fun s t h1 h2 h3 i j h4 r hr => (h s t h1 h2 h3 i j h4 r hr).trans (by linarith)

lemma LowerBounds.mono {X : Cell.AxisZ} {c n a T η M z A A' : ℝ} (hA : A ≤ A')
    (h : LowerBounds X c n a T η M z A) : LowerBounds X c n a T η M z A' :=
  fun s t h1 h2 h3 j h4 => ⟨(h s t h1 h2 h3 j h4).1,
    (neg_le_neg hA).trans (h s t h1 h2 h3 j h4).2⟩

/-- **Global bounds at real cuts**, L:goe-lattice, part 3. -/
theorem latticeTarget : LatticeTarget.{u} := by
  intro α hα v hv Ω _ P _ N B hm η T M hη hηT hM
  obtain ⟨S, ph, ⟨B₀, -, hcosts⟩, -, hcube⟩ := slabInputs α hα v hv Ω P N B hm
  obtain ⟨b₁, b₂, t₁, hb₁, hb₂, hscale⟩ := scale_root ph.pos hcube
  obtain ⟨F, C₂, k, hF, hC₂, hk, hcost⟩ := hcosts (1 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨t₂, hpoly⟩ := eventually_atTop.1 hF.polynomial
  obtain ⟨b, hb, hfloor⟩ := dual_floor hF (quadratic_gain hα hv)
  have hT : 0 < T := hη.trans_le hηT
  have rT := root_nonneg hT.le
  have Q0 := slabLog_nonneg (b₁ := b₁) hη hT hM
  have hFC := hF.C_ge
  set U := C₂ * (b₂ * root T) * (1 + slabLog η T M b₁) ^ k with hU
  set L := 9 / 8 * (F.C * (b₂ * root T)) + |v 0| * (C₂ * (1 + slabLog η T M b₁) ^ k) with hL
  have U0 : 0 ≤ U := by positivity
  have L0 : 0 ≤ L := by positivity
  set n₀ := max 1 (max (S.t₀ / η) (max (t₁ / η) (t₂ / η))) with hn₀
  refine ⟨7 / 8 * (b * min (1 / T) 1), C₂ + L + U, n₀, k, by positivity, by linarith,
    one_pos.trans_le (le_max_left _ _), hk, fun n hn a z u hu => ?_⟩
  have n1 : 1 ≤ n := (le_max_left _ _).trans hn
  have big {x : ℝ} (h : x / η ≤ n₀) : x ≤ n * η := (div_le_iff₀ hη).1 (h.trans hn)
  have h0 : S.t₀ ≤ n * η := big ((le_max_left _ _).trans (le_max_right _ _))
  have h1 : t₁ ≤ n * η :=
    big ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h2 : t₂ ≤ n * η :=
    big ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hTn : S.t₀ ≤ n * T := h0.trans (mul_le_mul_of_nonneg_left hηT (by linarith))
  have p := hcost (n * T) hTn (-(n * (a + T))) (round (root n ^ 2 * z)) u hu
  have v0 : 0 ≤ (1 + u) ^ k := by positivity
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans
    (p.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  filter_upwards [lineInput.2.2 α hα Ω P N B hm] with ω hω hbad hgood
  have r : Slab (wholeAxis N B ω) S F (v 0) n a T η M z u C₂ b₁ b₂ b k :=
    { axis := hω.1, search := hω.2, costs := hgood, scale_pos := ph.pos, hn := n1, hη := hη
      hηT := hηT, hM := hM, hu := hu, hC := hC₂, hFC := hFC, hq := hF.q_pos.le, hb₁ := hb₁
      hb₂ := hb₂, hb := hb, t₀_le := h0, scale := fun t ht => hscale t (h1.trans ht)
      poly := fun t ht => hpoly t (h2.trans ht), floor := hfloor }
  exact hbad ⟨r.upper.mono (mul_le_mul_of_nonneg_right (by linarith) v0),
    r.lower.mono (mul_le_mul_of_nonneg_right (by linarith) v0)⟩

end TetrominoDeposition.Goe
