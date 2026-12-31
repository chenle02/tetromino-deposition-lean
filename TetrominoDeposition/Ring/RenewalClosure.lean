/-
Le Chen. Successive resets and exact geometric spacings. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.GapLaw
public import TetrominoDeposition.Ring.GapEnds
public import TetrominoDeposition.Ring.TrialBlocks
public import TetrominoDeposition.Ring.ResetClosure
public import TetrominoDeposition.Ring.SpreadClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {g : Mark}

omit [NeZero L] in
lemma chance_bounds (ha : Admissible L μ) (hm : 0 < μ.real {g}) :
    0 < resetChance L μ g ∧ resetChance L μ g ≤ (3:ℝ)⁻¹ ^ 6 := by
  have hL : (3:ℝ) ≤ L := by exact_mod_cast ha.1
  have hu : μ.real {g} ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have he : μ.real {g} / (L : ℝ) ≤ (3:ℝ)⁻¹ := by
    rw [← one_div]
    exact div_le_div₀ zero_le_one hu (by norm_num) hL
  have hn : 6 ≤ 2*L := by have := ha.1; omega
  exact ⟨pow_pos (by positivity) _, (pow_le_pow_left₀ (by positivity) he _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)⟩

omit [NeZero L] in
lemma block_end (z : ℕ → Letter L) (k : ℕ) :
    (List.range ((k+1)*(2*L))).map z =
      (List.range (k*(2*L))).map z ++ testedBlock z k := by
  rw [Nat.succ_mul,blocks_list, prefix_list]
  rfl

theorem regeneration.{u} : Regeneration.{u} := by
  intro L _ μ _ ha g hg hm
  have hw := ha.2 g (fun hz => hm.ne' ((measureReal_eq_zero_iff (measure_ne_top μ {g})).mpr hz))
  obtain ⟨hl,_,v,Y,hv⟩ := twoSweeps L ha.1 g hw hg
  obtain ⟨b,hb,he⟩ := word_atom (μ := μ) hl (fun _ h => reset_mark h)
  obtain ⟨hp,hu⟩ := chance_bounds ha hm
  let p : unitInterval := ⟨resetChance L μ g, hp.le, hu.trans (by norm_num)⟩
  refine ⟨p,rfl,hp,hu,?_⟩
  intro S _ P _ Z h
  have ht := h.trials
  have hc : 0 < (wordLaw L μ (2*L)).real {b} := he.symm ▸ hp
  have hs (z : ℕ → Letter L) (i : ℕ) : Success g z i ↔ trials z i = b := by
    change List.ofFn (trials z i) = resetWord L g ↔ _
    rw [← hb]
    exact List.ofFn_injective.eq_iff
  refine ⟨fun n => ?_,fun ω i => gaps b (trials (Z ω)) i + 1,
    gaps_iid ht hc (p := p) he.symm, ?_⟩
  · simpa only [hs,comp_def,ne_eq,he,p] using ht.miss b n
  filter_upwards [ht.recurrent hc] with ω hr
  refine ⟨fun _ => Nat.succ_pos _,fun k => ⟨?_,?_⟩⟩
  · rw [hs]
    exact ⟨hit_sum hr k, fun ⟨m,hh⟩ => sum_hit hr m k hh⟩
  · intro hk f
    rw [block_end, show testedBlock (Z ω) k = resetWord L g from hk, run_append]
    exact (hv _).2.trans (hv 0).2.symm

end TetrominoDeposition.Ring
