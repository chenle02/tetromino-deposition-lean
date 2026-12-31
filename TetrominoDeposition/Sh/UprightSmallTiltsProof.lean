/-
Le Chen. T:sh-order, I3, L:sh-i3. I3b. Near-zero tilts, tails and the common past. Book,
Chapter 20. Adapts Sh.Strict.Closure to the hypotheses of BAR1.
-/
module

public import TetrominoDeposition.Sh.UprightMeanPowerProof
public import TetrominoDeposition.Sh.UprightStrict.SpeedBend
public import TetrominoDeposition.Sh.UprightStrict.Ladder
public import TetrominoDeposition.Sh.UprightStrict.CommonPast
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Speed

namespace UprightStrict

lemma Bent.mono {g g' : ℝ → ℝ} {lo hi lo' hi' C β : ℝ} (h : Bent g g' lo hi C β) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : Bent g g' lo' hi' C β :=
  have s : Icc lo' hi' ⊆ Icc lo hi := Icc_subset_Icc h1 h2
  ⟨h.convex.subset s (convex_Icc _ _), fun x hx => h.deriv x (s hx),
    fun x hx y hy => h.holder x (s hx) y (s hy)⟩

/-- A strictly convex function on [-h,h] is affine near no interior point. -/
lemma not_affine {g : ℝ → ℝ} {h e : ℝ} (hg : StrictConvexOn ℝ (Icc (-h) h) g) (he : |e| < h) :
    NotInteriorAffine g e := by
  rintro ⟨x, y, m, c, hx, hy, aff⟩
  obtain ⟨e1, e2⟩ := abs_lt.1 he
  set p := max x (-h) with hp
  set q := min y h with hq
  have p1 : p < e := max_lt hx e1
  have q1 : e < q := lt_min hy e2
  have hpI : p ∈ Icc (-h) h := ⟨le_max_right _ _, by linarith⟩
  have hqI : q ∈ Icc (-h) h := ⟨by linarith, min_le_right _ _⟩
  have k := hg.2 hpI hqI (by linarith : p ≠ q) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have px : x ≤ p := le_max_left _ _
  have qy : q ≤ y := min_le_left _ _
  simp only [smul_eq_mul] at k
  rw [aff p ⟨px, by linarith⟩, aff q ⟨by linarith, qy⟩,
    aff (1/2*p + 1/2*q) ⟨by linarith, by linarith⟩] at k
  linarith

end UprightStrict

open UprightStrict

/-- I3b. One radius works for the strict Hölder estimate, the two-sided exponential
bond tail and the comparison with every chosen attaining law. -/
theorem uprightNearZero.{u} : UprightNearZero.{u} := by
  intro growth stat mp
  obtain ⟨Ω₀, _, P₀, _, N₀, _, clocks⟩ := Cell.bits_exist.{u} 1
  have hN₀ : Clocks P₀ N₀ := clocks.1
  obtain ⟨g, hg⟩ := speed_exists growth.2.1
  obtain ⟨g', same, rays, att⟩ := stat.1
  have match_speed : g' = g := (same Ω₀ P₀ N₀ hN₀).symm.trans (hg Ω₀ P₀ N₀ hN₀).1
  subst g'
  obtain ⟨a, β, C₁, ha, hβ, hC₁, near⟩ := speed_bent growth stat mp rays hg
  have bent := near Ω₀ P₀ N₀ hN₀
  obtain ⟨c₁, q, w, b, σ, rungs⟩ := rungs_exist (bent.mono (lo' := a) (hi' := 2*a) (by linarith)
    (by linarith)) hC₁ hβ (by linarith)
  obtain ⟨C₂, c, -, hc, tail⟩ := bond_tail growth.2.2 hg rungs ha.le
  have grow {x : ℝ} (hx : 0 ≤ x) : C₁ * x ≤ max C₁ C₂ * x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  refine ⟨a, β, max C₁ C₂, c, g, ha, hβ, lt_max_of_lt_left hC₁, hc, ?_, ?_, ?_⟩
  · intro Ω _ P _ N hN
    refine ⟨(hg Ω P N hN).1, fun t i e x he hx => ?_⟩
    have site : P.real {ω | x < |Upright.Equilibrium.bond N t e i ω|} =
        P.real {ω | x < |Upright.Equilibrium.bond N t e 0 ω|} :=
      congrArg ENNReal.toReal (((bond_site hN t e i).comp continuous_abs.measurable).measure_mem_eq
        (measurableSet_Ioi (a := x)))
    rw [site]
    exact (tail Ω P N hN t e x he hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · exact ⟨bent.convex, deriv g, bent.deriv,
      fun x hx y hy => (bent.holder x hx y hy).trans (grow (by positivity))⟩
  · intro e he
    have heh : |e| < 4*a := by linarith
    obtain ⟨ν, hν, gain⟩ := att e (not_affine bent.convex heh)
    have := hν.1
    refine ⟨ν, hν, gain, fun Ω _ P _ N hN r _ hr i => ?_⟩
    exact past_norm hν hN hc (fun ε hε => past_measure growth.2.2 hg bent hC₁ hβ heh hν hN hε)
      (fun t x hx => tail Ω P N hN t e x he hx) hr i

/-- The full L:sh-i3 conclusion with its four named inputs. -/
theorem uprightSmallTilts.{u} (I₁ : UprightGrowth.{u}) (I₂ : UprightEquilibrium.{u})
    (U₃ : ChordVarianceTest.{u}) (V : LineVariance.EveryJarLower.{u}) :
    Upright.Tilts.MeanPower.{u} ∧ Upright.Tilts.NearZero.{u} :=
  have m := uprightMeanPowerFromChord I₁ U₃ V
  ⟨m, uprightNearZero I₁ (I₂ I₁) m⟩

end TetrominoDeposition.Sh
