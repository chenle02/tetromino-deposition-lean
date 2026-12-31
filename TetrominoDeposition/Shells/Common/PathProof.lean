/-
Le Chen. A positive segment lies in one of the fixed translates of the central band. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.PathRequirements
public import TetrominoDeposition.Shells.Common.PathLift
public import TetrominoDeposition.Shells.Common.PathSpread
public import TetrominoDeposition.Shells.Common.PathShifts
public import TetrominoDeposition.Shells.Interior.CertFinite
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
namespace Path

lemma leftmost {X : AxisZ} {p : History} (hp : p.Valid X none) :
    ∃ c, p.On none c ∧ ∀ d, p.On none d → p.site c ≤ p.site d := by
  let V := p.site '' {c | p.On none c}
  have hf : V.Finite := (Interior.cert_sites_finite p).subset fun _ ⟨c,_,he⟩ => ⟨c,he⟩
  have h₀ : p.site p.first ∈ V :=
    ⟨p.first,⟨hp.1,le_rfl,hp.2.2.1⟩,rfl⟩
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_min_image id ⟨_,hf.mem_toFinset.mpr h₀⟩
  obtain ⟨c,hc,rfl⟩ := hf.mem_toFinset.mp hx
  exact ⟨c,hc,fun d hd => hm _ (hf.mem_toFinset.mpr ⟨d,hd,rfl⟩)⟩

end Path

lemma cover_success {v u b y W x L : ℝ} {X : AxisZ} (hc : Cutting X)
    (hW : 4 ≤ W) (hL : 0 < L) (hx : 0 < x)
    (hu : ∀ p, Segment u b y (3*W) X p → p.centered v ≤ L)
    (hd : ∀ p, Segment u b y (3*W) X p →
      W ≤ |(p.displacement:ℝ)| → p.centered v ≤ -4*L) :
    ∀ p, Success v u (u+b) (3*W) x y X p →
      ∃ i ∈ shifts W, Success v u (u+b) W x (y+i) X p := by
  rintro p ⟨hp,ha,hb,hJ,hs⟩
  have hseg : Segment u b y (3*W) X p := ⟨hp,ha,hb,hJ⟩
  obtain ⟨c,hc',hmin⟩ := Path.leftmost hp
  have hw : |(p.site c:ℝ)-y| ≤ 3*W := hJ c hc'
  obtain ⟨i,hi,hl,hr⟩ := Path.centre hW hw
  refine ⟨i,hi,hp,ha,hb,?_,hs⟩
  intro d hd'
  have h₁ : (p.site c:ℝ) ≤ p.site d := Int.cast_le.mpr (hmin d hd')
  have h₂ := (abs_lt.mp (Path.distance hc hL hu hd hseg (hx.trans_le hs) hc' hd')).2
  change |(p.site d:ℝ)-(y+i)| ≤ W
  exact abs_le.mpr ⟨by linarith only [h₁,hr],by linarith only [h₂,hl]⟩

end TetrominoDeposition.Shells.Common
