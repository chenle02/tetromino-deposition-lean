/- Le Chen. T:width-limit. Coupling at a fixed site along moving times. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Board
public import TetrominoDeposition.Cell.QuietCut

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

private lemma quiet_height {n : Counts} (hn : good n) (b : Marks) {t : Time}
    (ht : ∀ a, ¬ ring n a t) (x : ℤ) :
    ∀ᶠ v in 𝓝 t, lineHeight n b v x = lineHeight n b t x := by
  rw [← nhdsLT_sup_nhdsGE, ← nhdsGT_sup_nhdsWithin_singleton, eventually_sup, eventually_sup]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [quiet_left hn.1 b x t, self_mem_nhdsWithin] with v hv hlt
    refine flow_quiet reads_raise hn 0 0 (le_of_lt hlt) ?_
    intro r hr hc
    rcases hr.2.eq_or_lt with rfl | he
    · obtain ⟨a, _, hfire, _⟩ := hc
      exact ht a hfire.1
    · exact hv r ⟨hr.1, he⟩ hc
  · filter_upwards [quiet_right hn.1 b x t, self_mem_nhdsWithin] with v hv hlt
    exact (flow_quiet reads_raise hn 0 0 (le_of_lt hlt) hv).symm
  · simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} {N : Ω → Counts} {B : Ω → Marks}

/-- The same finite search depth up to time t+1 works for every sufficiently late index. -/
lemma moving (h : Inputs μ P N B) {L : ℕ → ℕ} [∀ i, NeZero (L i)]
    (hL : Tendsto L atTop atTop) {s : ℕ → Time} {t : Time}
    (hs : Tendsto s atTop (𝓝 t)) (q : ℕ) (x : ℤ) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, board (L i) (N ω) (B ω) (s i) (x : ZMod (L i)) ^ q =
      site q t x (N ω) (B ω) := by
  have quiet : ∀ᵐ ω ∂P, ∀ a, ¬ ring (N ω) a t :=
    ae_all_iff.mpr fun a => Cell.quiet_at h.1 a t
  filter_upwards [(depth_and_good h.1).2, quiet] with ω hn ht
  obtain ⟨k, hk⟩ := hn.2 0 (t + 1) bot_le x
  filter_upwards [hL.eventually (eventually_ge_atTop (9 + 8 * (k+1) + 2 * x.natAbs)),
    hs.eventually (gt_mem_nhds (show t < t + 1 from lt_add_of_pos_right _ zero_lt_one)),
    hs.eventually (quiet_height hn (B ω) ht x)] with i hi htime he
  have hd : ¬ chain (N ω) 0 (k+1) x (Ioc 0 (s i)) := fun hc =>
    hk (Graphical.chain_mono hc (Ioc_subset_Ioc_right (le_of_lt htime)))
  have hnear : ∀ z, |z-x| ≤ 4 * ((k+1 : ℕ) : ℤ) → centerRep (L i) (z : ZMod (L i)) = z := by
    intro z hz
    apply G2.rep_small
    have hx := Int.natCast_natAbs x
    have hb := abs_sub_abs_le_abs_sub z x
    omega
  have e := G2.answer_height (L := L i) (by omega) hn.1
    (flow_answer reads_raise hn (B ω) 0 0 (s i) x) (G2.prefix_closed _ hn.1 (s i)) hd hnear
  rw [site, ← he]
  exact congrArg (fun y : ℝ => y ^ q) e

end TetrominoDeposition.FiniteRing.Limit
