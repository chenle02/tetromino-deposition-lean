/-
Le Chen. A near optimum for its own pair induces a priced central contender. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Interior.ThroughPrice
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Diameter (splice_restrict splice_reward splice_replace)

variable {a t y w b s l : ℝ} {X : AxisZ} {p : History}
  {J : Set ℤ} {U V : CylTable} {c e : Layer}

lemma vertex_score (hc : Cutting X) (hp : p.Across X none c e)
    (hu : outerTable c (before s) J X U) (hv : outerTable (after (s+l)) e J X V)
    (hw : p.Within (before s) (after (s+l)))
    (hi : p.start ∈ J) (hj : p.site (before s) ∈ J) (hk : p.site (after (s+l)) ∈ J) :
    Scores (slab s l X) (vertexPrice p.start p.finish J U V)
      (p.restrict (before s) (after (s+l))) (p.reward : ℝ) := by
  have hl : IsLayer none (before s) := .inl rfl
  have hr : IsLayer none (after (s+l)) := .inr (.inl rfl)
  obtain ⟨hp',ha,hb⟩ := splice_restrict hc hp.1 hl hr hw
  obtain ⟨hq,h₁,h₂,hr',h₃,h₄⟩ := Diameter.splice_outer hc hp hl hr hw
  let q := p.restrict p.first (before s)
  let r := p.restrict (after (s+l)) p.last
  have hU : (p.start,p.site (before s),q.reward) ∈ U :=
    (hu _).mpr ⟨q,hq,h₁.symm ▸ hi,Prod.ext h₁ (Prod.ext h₂ rfl)⟩
  have hV : (p.site (after (s+l)),p.finish,r.reward) ∈ V :=
    (hv _).mpr ⟨r,hr',h₃.symm ▸ hk,Prod.ext h₃ (Prod.ext h₄ rfl)⟩
  refine ⟨hp',0 + (q.reward:ℝ) + r.reward,?_,?_⟩
  · rw [ha,hb]
    exact ⟨hj,hk,0,_,_,hU,hV,rfl⟩
  · rw [splice_reward hc hp.1 hl hr hw,Int.cast_add,Int.cast_add,zero_add]
    exact add_right_comm _ _ _

lemma vertex_contender (hc : Cutting X) (hf : FiniteSearch X)
    (hp : Own a t y w b X p)
    (hu : outerTable c (before s) J X U) (hv : outerTable (after (s+l)) e J X V)
    (hw : p.Within c e) (hi : IsLayer none c) (hj : IsLayer none e)
    (hk : (p.restrict c e).Within (before s) (after (s+l)))
    (hb : (p.restrict c e).Confined none J) :
    Contender (slab s l X) (vertexPrice (p.site c) (p.site e) J U V) b
      ((p.restrict c e).restrict (before s) (after (s+l))) := by
  have hs := Diameter.contender_slab hp.2.2
  obtain ⟨hr,h₁,h₂⟩ := splice_restrict hc hs.1 hi hj hw
  have hz := vertex_score hc hr hu hv hk (by
    rw [Diameter.splice_start hc hr.1]
    exact hb c ⟨hi,le_rfl,hw.2.1⟩)
    (hb _ ⟨.inl rfl,hk.1,hk.2.1.trans hk.2.2⟩)
    (hb _ ⟨.inr (.inl rfl),hk.1.trans hk.2.1,hk.2.2⟩)
  rw [h₁,h₂] at hz
  obtain ⟨n,f,r,_,he⟩ := vertex_price_list (p.site c) (p.site e) J U V
  refine cyl_compete hf ⟨n,f,r,he⟩ hz fun q z hq => ?_
  obtain ⟨u,hu',hx,hy,hg⟩ := vertex_join hc hu hv hq
  obtain ⟨m,hm,hx',hy',hm'⟩ := splice_replace hc hs hw hu' hx hy
  have h := own_bound hp hm hx' hy'
  rw [hm',Int.cast_add,Int.cast_sub,hg] at h
  linarith only [h]

end TetrominoDeposition.Shells.Interior
