/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Gains/Local.lean.
-/
module
public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

public import TetrominoDeposition.Cell.PricesWaitTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.UprightSpatial.Moments.Gains

open Upright
open Upright.Spatial (sites count)
open Positions
open Graphical
open Cell (ClockField fieldOf)

universe u

def jump (x : Counts) (s : Time) (i : ℤ) (m : ℕ) : Prop :=
  ∃ j : ℤ, |j-i| ≤ 1 ∧ 2 * (2:ℝ)^m <
    |BarTest.free x s j - BarTest.free x s i|

lemma tests (hr : Replay.BarRange.{u}) :
    ∀ om : ℝ, 0 < om → om < 1 → ∃ K c : ℝ, 2 ≤ K ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (s : Time) (i : ℤ) (m : ℕ),
      ∃ Ψ : ℕ → Set ClockField,
        Cell.Redraw.TestList P N (fun _ => full) s i om (1/32) K c (32*2^m)
          (fun e => e+m) (fun _ => 0) (fun _ => 0) (fun _ => univ) Ψ ∧
        ∀ᵐ p ∂P, jump (N p) s i m →
          fieldOf (N p) full ∈ Cell.Redraw.failed s (fun _ => univ) Ψ := by
  intro om hom hom1
  obtain ⟨C,c,hC,hc,H⟩ := hr om hom hom1
  refine ⟨C+2,c,by linarith,hc,?_⟩
  intro Ω _ P _ N hN s i m
  have hm : 1 ≤ (2:ℕ)^m := one_le_pow₀ (by norm_num)
  obtain ⟨Ψ,hl,hp⟩ := H s i (2^m) hm
  obtain ⟨hf,hd⟩ := hp Ω P N hN
  have h := Cell.Competition.range_list (μ:=P) (N:=N) (M:=fun _ => full)
    (om:=om) (K:=C+2) (C:=C) (c:=c) (by linarith) (by linarith) m s i hl hd
  refine ⟨Ψ,⟨fun e => ⟨?_,(h.1 e).2⟩,h.2⟩,?_⟩
  · exact (show (1:ℝ)/32 * (32*2^m) = 1/4 * (4*2^m) by ring).trans_le (h.1 e).1
  · filter_upwards [hf] with p hp' hj
    obtain ⟨j,hj,hb⟩ := hj
    obtain ⟨e,he⟩ := hp' ⟨j,hj.trans (by exact_mod_cast hm),by push_cast; exact hb⟩
    exact ⟨e,mem_univ _,he⟩

end TetrominoDeposition.Sh.UprightSpatial.Moments.Gains
