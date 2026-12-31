/-
Le Chen. T:rate-classification, applying the two word constructions. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.RateClassification.Constant
public import TetrominoDeposition.FiniteRing.SmallWordsClosure
public import TetrominoDeposition.FiniteRing.LargeWordsClosure
public import TetrominoDeposition.FiniteRing.WordProjectionClosure
public import TetrominoDeposition.Ring.ModelClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing.Rate

open Graphical TetrominoDeposition.Ring

universe u

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]

lemma unique {a b : ℝ} (ha : Admissible L μ)
    (h : HasVarianceRate.{u} L μ a) (k : HasVarianceRate.{u} L μ b) : a = b := by
  obtain ⟨_,_,_,_,law⟩ := modelAndClocks.{u} L ha.1
  obtain ⟨Ω,m,P,hP,N,B,hm⟩ := (law μ ha).1
  obtain ⟨_,_,_,_,_,hz,_,_⟩ := ((law μ ha).2 Ω P).2 N B hm
  exact tendsto_nhds_unique (h Ω P _ hz) (k Ω P _ hz)

lemma bound (ha : Admissible L μ) (hp : 0 < interactionMass μ) (he : ¬ ExceptionalJar L μ)
    {σ : ℝ} (hs : HasVarianceRate.{u} L μ σ) :
    let c := 1 / (L : ℝ)^2 *
      (if L ≤ 9 then rateCoefficient 146 (LineVariance.leastMass μ)
       else rateCoefficient 44 (interactionMass μ / 38))
    0 < c ∧ c ≤ σ := by
  obtain ⟨σ',_,hs',proj⟩ := wordProjection.{u} L μ ha hp
  have hσ := unique ha hs hs'
  subst σ'
  have hpos : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  dsimp only
  split
  · rename_i hL
    obtain ⟨v,w,W,hi,hl,hm⟩ := smallWords L μ ha hL hp he
    have hq := least hp
    refine ⟨mul_pos (by positivity) (positive hq.1 _), ?_⟩
    have h := proj v w _ _ W (fun g _ => hi g) (fun b hb => (hm b hb).1)
    exact (compare μ (Test.region_card W) (by decide : 1 ≤ 146) v hl hq.1 hq.2
      (fun b hb => (hm b (List.mem_append_left _ hb)).2)).trans h
  · rename_i hL
    obtain ⟨⟨g,hg⟩,gen⟩ := largeWords L μ ha (by omega) hp
    obtain ⟨v,w,W,hi,hl,hm⟩ := gen g hg
    have hq : 0 < interactionMass μ / 38 := by positivity
    have hu : interactionMass μ / 38 ≤ 1 := hg.2.trans measureReal_le_one
    have hall (b : Letter L) (hb : b ∈ v ++ w) : interactionMass μ / 38 ≤ μ.real {b.2} :=
      by rw [hm b hb]; exact hg.2
    refine ⟨mul_pos (by positivity) (positive hq _), ?_⟩
    have h := proj v w _ _ W (fun g _ => hi g) (fun b hb => hq.trans_le (hall b hb))
    exact (compare μ (Test.region_card W) (by decide : 1 ≤ 44) v hl hq hu
      (fun b hb => hall b (List.mem_append_left _ hb))).trans h

end TetrominoDeposition.FiniteRing.Rate
