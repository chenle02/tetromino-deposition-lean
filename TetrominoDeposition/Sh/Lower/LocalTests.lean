/-
Le Chen. T:sh-order. The adjacent-pair list for redraw at each dyadic allowance. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.LocalPair
public import TetrominoDeposition.Cell.PricesWaitTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell (ClockField fieldOf)

universe u

lemma local_tests (hL : AnchorSpatial.{u}) :
    ∀ om : ℝ, 0 < om → om < 1 → ∃ K c : ℝ, 2 ≤ K ∧ 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ (s : Time) (i : ℤ) (m : ℕ),
      ∃ Ψ : ℕ → Set ClockField,
        Cell.Redraw.TestList P N (fun _ => full) s i om (1/8) K c (8*2^m)
          (fun e => e+m) (fun _ => 0) (fun _ => 0) (fun _ => univ) Ψ ∧
        ∀ᵐ p ∂P, 2 * (2:ℝ)^m <
          |Contacts.continuation (N p) s (i+1) - Contacts.continuation (N p) s i| →
          fieldOf (N p) full ∈ Cell.Redraw.failed s (fun _ => univ) Ψ := by
  intro om hom hom1
  obtain ⟨C,c,hC,hc,H⟩ := local_pair hL hom hom1
  refine ⟨C+2,c,by linarith,hc,?_⟩
  intro Ω _ P _ N hN s i m
  obtain ⟨Ψ,hl,hp,hf⟩ := H Ω P N hN s i (2^m) (one_le_pow₀ (by norm_num))
  have h := Cell.Competition.range_list (μ:=P) (N:=N) (M:=fun _ => full)
    (om:=om) (K:=C+2) (C:=C) (c:=c) (by linarith) (by linarith) m s i hl hp
  refine ⟨Ψ,⟨fun e => ⟨?_,(h.1 e).2⟩,h.2⟩,?_⟩
  · exact (show (1:ℝ)/8 * (8*2^m) = 1/4 * (4*2^m) by ring).trans_le (h.1 e).1
  · filter_upwards [hf] with p hp' hd
    obtain ⟨e,he⟩ := hp' (by push_cast; exact hd)
    exact ⟨e,mem_univ _,he⟩

end TetrominoDeposition.Sh.Lower
