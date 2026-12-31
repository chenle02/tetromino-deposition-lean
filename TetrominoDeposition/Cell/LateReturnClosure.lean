/-
Le Chen. From successful replacements to LateChange. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnLaw

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

open LateReturn

/-- Use the same catalogue, passing cover and constants, with a
single winner chosen before the site and the slot. -/
theorem lateReturnSupply : LateReturnSupply.{u} := by
  intro α _ input
  obtain ⟨η, he, he1, chooseP⟩ := input
  refine ⟨η, he, he1, fun ω hw hw' => ?_⟩
  obtain ⟨P₀, hp, chooseTests⟩ := chooseP ω hw hw'
  refine ⟨P₀, hp, fun P hP => ?_⟩
  obtain ⟨c₀, K, c, A₀, hc₀, hk, hc, ha₀, step⟩ := chooseTests P hP
  refine ⟨c₀, K, c, A₀, hc₀, hk, hc, ha₀, fun A hA => ?_⟩
  obtain ⟨B, H, hb, hh, site⟩ := step A hA
  refine ⟨B, H, hb, hh, fun Ω _ μ _ N M hm t ht n hn h hH s hs hst a => ?_⟩
  have hy : 1 ≤ (n:ℤ) := by exact_mod_cast hn
  obtain ⟨W, hW, win⟩ := common_winner hm hst hy a
  refine ⟨W, hW, win, fun i => ?_⟩
  obtain ⟨lev, u, z, G, F, S, hl, hS, cover, repl⟩ :=
    site Ω μ N M hm t ht n hn h hH s hs hst a i
  refine ⟨lev, u, z, G, F, S, hl, hS, cover, fun q => ?_⟩
  refine LateReturn.pay hm hst hy win (hS q) ?_ (repl q)
  filter_upwards [cover] with w hw
  intro hq
  have hmem := hw.mpr (mem_iUnion.mpr ⟨q, hq⟩)
  exact ⟨hmem.1.1, hmem.1.2.1⟩

end TetrominoDeposition.Cell
