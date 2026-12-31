/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6f, Chapter 20. Select the endpoint on one space.
Adapted from Cell.PowerReturnMove and PowerReturnEnd.
-/
module

public import TetrominoDeposition.Sh.UprightRate.ReturnBlock
public import TetrominoDeposition.Sh.UprightRate.ReturnScores

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell
open Shells CuttingPlanarity BarTest
open Anchor (pre post axis Span span_pre used step_info)
open Function
open scoped Classical

namespace Return

variable {I : ℝ → ℝ}

open Cell.SpatialTest
open Cell.Return (field_law depthOf chain_translate)

/-- The chance of a block of m units with displacement x and reward z. -/
def chance (P : Measure Ω) (N : Ω → Counts) (m : Time) (x : ℤ) (z k : ℕ) : ℝ :=
  P.real {ω | fieldOf (N ω) full ∈ blockTest 0 m 0 x z k}

lemma chance_same {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} (h : Clocks P N) (g : Clocks Q N')
    (m : Time) (x : ℤ) (z k : ℕ) : chance P N m x z k = chance Q N' m x z k :=
  congrArg ENNReal.toReal
    ((field_law (AnchorTest.marked h) (AnchorTest.marked g)).measure_mem_eq
      (blockTest_local 0 m 0 x z k).measurableSet)

theorem block_chance (h : Clocks P N) (s m : Time) (y x : ℤ) (z k : ℕ) :
    P.real {ω | fieldOf (N ω) full ∈ blockTest s (s+m) y (y+x) z k} = chance P N m x z k := by
  have space : P {ω | fieldOf (N ω) full ∈ blockTest 0 m y (y+x) z k} =
      P {ω | fieldOf (N ω) full ∈ blockTest 0 m 0 x z k} := by
    have hs := shifted_inputs (AnchorTest.marked h) y
    refine Eq.trans (measure_congr (Filter.eventuallyEqSet_iff.2 ?_))
      ((field_law hs (AnchorTest.marked h)).measure_mem_eq
        (blockTest_local 0 m 0 x z k).measurableSet)
    filter_upwards [search_event h, search_event hs.1] with ω h₁ h₂
    change fieldOf (N ω) full ∈ _ ↔
      fieldOf (shift y (N ω)) full ∈ blockTest 0 m 0 x z k
    have h0 : (0:Time) ≤ m := zero_le
    rw [blockTest_iff h₁.1 h0, blockTest_iff h₂.1 h0,
      word_shift, chain_translate, zero_add, add_comm x y]
  have time : P {ω | fieldOf (N ω) full ∈ blockTest s (s+m) y (y+x) z k} =
      P {ω | fieldOf (N ω) full ∈ blockTest 0 m y (y+x) z k} := by
    have r := ((freshRegions 1 Ω P N _ (AnchorTest.marked h)).2.2 fun _ => s).2.2.2
    refine Eq.trans (measure_congr (Filter.eventuallyEqSet_iff.2 ?_))
      (r.measure_mem_eq (blockTest_local 0 m y (y+x) z k).measurableSet)
    filter_upwards [search_event h] with ω h₁
    have e : restart (fun _ => s) (fieldOf (N ω) full) =
        fieldOf (elapsed s (N ω)) (full) := by
      funext p τ
      exact (Competition.field_elapsed h₁.1.1 full s p τ).symm
    change fieldOf (N ω) full ∈ blockTest s (s+m) y (y+x) z k ↔
      restart (fun _ => s) (fieldOf (N ω) full) ∈ blockTest 0 m y (y+x) z k
    rw [e, blockTest_iff h₁.1 le_self_add,
      blockTest_iff (elapsed_good h₁.1 s) (zero_le : (0:Time) ≤ m),
      word_resume h₁.1]
  exact congrArg ENNReal.toReal (time.trans space)

theorem mirror_chance (h : Clocks P N) (s m : Time) (y x : ℤ) (z k : ℕ) :
    P.real {ω | fieldOf (N ω) full ∈ mirrorTest s (s+m) (y+x) y z k} = chance P N m x z k := by
  have hr := reflect_inputs (AnchorTest.marked h)
  have e : -y = -(y+x) + x := by ring
  have a := block_chance hr.1 s m (-(y+x)) x z k
  rw [← e] at a
  exact a.trans (chance_same hr.1 h m x z k)

/-- Every shallow score has an endpoint within the deterministic range. -/
lemma score_block (h : Clocks P N) (K m z : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ scoreSet N K m z →
      ∃ x ∈ Finset.Icc (-(4*((K*m:ℕ):ℤ))) (4*((K*m:ℕ):ℤ)),
        fieldOf (N ω) full ∈ blockTest 0 (m:Time) 0 x z (K*m) := by
  filter_upwards [search_event h] with ω hω ⟨hz,hd⟩
  obtain ⟨p,hp,hy,hw⟩ := (flat_max hω.1 (s := 0) (t := m) bot_le 0).1
  obtain ⟨⟨q,hr⟩,hv⟩ := (PathProof.moves_iff hω.1 (s := 0) bot_le).mpr ⟨p,hp,hy,rfl,rfl,rfl⟩
  have hh := no_chain hω.2 hd
  have hlen := AnchorTest.short_route hr hh
  rw [History.word,List.length_map] at hlen
  have hdist := (pay_range hω.1 bot_le hp).2.2
  rw [hy,Int.cast_zero,sub_zero] at hdist
  have hdist' : |p.finish| ≤ (p.steps.length : ℤ) := by exact_mod_cast hdist
  rw [abs_le] at hdist'
  refine ⟨p.finish,Finset.mem_Icc.mpr (by omega),
    (blockTest_iff hω.1 (s := 0) bot_le).mpr ⟨⟨p.word,q,hr,?_⟩,hh⟩⟩
  exact (hz.symm.trans hw.symm).le.trans_eq hv

/-- The choice of the endpoint. -/
theorem end_exists (h : Clocks P N) (K m z : ℕ) :
    ∃ x : ℤ, |x| ≤ 4*((K*m:ℕ):ℤ) ∧
      scoreProb P N K m z ≤ (8*((K*m:ℕ):ℝ)+1) * chance P N (m:Time) x z (K*m) := by
  obtain ⟨D,hD⟩ : ∃ D, D = K*m := ⟨_,rfl⟩
  let S := Finset.Icc (-(4*(D:ℤ))) (4*(D:ℤ))
  have hcard : (S.card : ℝ) = 8*(D:ℝ)+1 := by
    have : S.card = 8*D+1 := by simp only [S, Int.card_Icc]; omega
    rw [this]; push_cast; ring
  have cover : scoreProb P N K m z ≤ ∑ x ∈ S, chance P N (m:Time) x z (K*m) := by
    have a : P (scoreSet N K m z) ≤
        P (⋃ x ∈ S, {ω | fieldOf (N ω) full ∈ blockTest 0 (m:Time) 0 x z (K*m)}) := by
      refine measure_mono_ae ?_
      filter_upwards [score_block h K m z] with ω hω hmem
      obtain ⟨x,hx,hb⟩ := hω hmem
      rw [← hD] at hx
      exact mem_biUnion hx hb
    exact (ENNReal.toReal_mono (measure_ne_top P _) a).trans (measureReal_biUnion_finset_le _ _)
  have hne : S.Nonempty := ⟨0,Finset.mem_Icc.2 (by omega)⟩
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun x => chance P N (m:Time) x z (K*m)) hne
  refine ⟨x,abs_le.2 (hD ▸ Finset.mem_Icc.1 hx),cover.trans ?_⟩
  refine (Finset.sum_le_card_nsmul S _ _ hmax).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, hcard, hD]

end Return

end TetrominoDeposition.Sh.Upright.Gain
