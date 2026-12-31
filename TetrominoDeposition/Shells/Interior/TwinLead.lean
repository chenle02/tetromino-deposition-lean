/-
Le Chen. A small loss at the path’s own pair places its midpoint in the test. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.TwinBest
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Diameter (Data panel slab spliceFace splicePanel)
open Variables (Scales)

variable {a t v w y b : ℝ} {X : AxisZ} {p q : History}

lemma twin_loss (hp : panel a t X p) (hq : panel a t X q) (v : ℝ) :
    p.cost v - q.cost v = (q.reward:ℝ) - p.reward := by
  rw [History.cost,History.cost,History.duration,History.duration,hp.2.1,hp.2.2,hq.2.1,hq.2.2]
  ring

lemma TwinBest.nonneg (h : TwinBest a t X p q) (hp : panel a t X p) (v : ℝ) :
    0 ≤ p.cost v - q.cost v := by
  rw [twin_loss hp h.1]
  exact sub_nonneg.mpr (Int.cast_le.mpr (h.2.2 p hp ⟨rfl,rfl⟩))

lemma TwinBest.mid (h : TwinBest a t X p q) (hp : panel a t X p)
    (hc : Cutting X) (ht : 0 < t) (hz : ∀ z, ¬ Launch X (a+t) z)
    (hs : p.start ∈ siteWindow y w) (he : p.finish ∈ siteWindow y w)
    (hb : p.cost v - q.cost v ≤ b) :
    p.site (middle a t) ∈ Mid a t y w b X := by
  obtain ⟨hp',hf⟩ := shut_panel hz hp
  obtain ⟨hq',hg⟩ := shut_panel hz h.1
  let f := Pairs (m := 1) (fun _ => (p.start,p.finish)) (fun _ => 0)
  have hmax : Maximum (slab a t X) f ↑(q.reward : ℝ) := by
    refine Diameter.maximum_iff.mpr ⟨⟨_,hq',0,⟨0,?_,rfl⟩,(zero_add _).symm⟩,?_⟩
    · exact Prod.ext h.2.1.1.symm (hg.trans h.2.1.2).symm
    · rintro r u ⟨hr,z,⟨j,hj,hz'⟩,hu⟩
      obtain ⟨hr',hs',he',hw,_⟩ := twin_trim (v := v) hc ht hz hr
      have h₁ : p.start = r.start := congrArg Prod.fst hj
      have h₂ : p.finish = r.finish := congrArg Prod.snd hj
      have hu' := h.2.2 _ hr' ⟨hs'.trans h₁.symm,he'.trans h₂.symm⟩
      rw [hw] at hu'
      have hz'' : z = 0 := hz'.symm
      rw [hu,hz'',zero_add]
      exact Int.cast_le.mpr hu'
  refine ⟨shut p (a+t),⟨hs,?_,?_⟩,rfl⟩
  · rwa [hf]
  · change Contender _ (Pairs (m := 1)
      (fun _ => (p.start,(shut p (a+t)).finish)) (fun _ => 0)) _ _
    rw [hf]
    rw [twin_loss hp h.1] at hb
    exact (Diameter.contender_at hmax).mpr ⟨p.reward,
      ⟨hp',0,⟨0,Prod.ext rfl hf.symm,rfl⟩,(zero_add _).symm⟩,hb⟩

end TetrominoDeposition.Shells.Interior
