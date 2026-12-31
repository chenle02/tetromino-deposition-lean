/-
Le Chen. T:sh-order, I11c. A positive segment lies in one translated central box. Book,
Chapter 20. Adapts Shells.Common.PathSpread and PathProof.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Cuts
public import TetrominoDeposition.Shells.Common.PathProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.A3

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

variable {A : Payment} {u b y w v W L : ℝ} {X : AxisZ} {p : History} {c d : Layer}

lemma ordered_distance (hc : Cutting X) (hL : 0 < L)
    (hu : ∀ q, Segment u b y (3*W) X q → score A v q ≤ L)
    (hd : ∀ q, Segment u b y (3*W) X q →
      W ≤ |(q.displacement:ℝ)| → score A v q ≤ -4*L)
    (hp : Segment u b y (3*W) X p) (hx : 0 < score A v p)
    (h₁ : p.On none c) (h₂ : p.On none d) (hle : c ≤ d) :
    |(p.site d:ℝ)-p.site c| < W := by
  by_contra! hfar
  have hw : p.Within c d := ⟨h₁.2.1,hle,h₂.2.2⟩
  have hleft := hu _ (hp.restrict hc hp.1.1 h₁.1 ⟨le_rfl,h₁.2⟩)
  have hright := hu _ (hp.restrict hc h₂.1 hp.1.2.1 ⟨h₂.2.1,h₂.2.2,le_rfl⟩)
  obtain ⟨_,hs,hf⟩ := Diameter.splice_restrict hc hp.1 h₁.1 h₂.1 hw
  have hmid := hd _ (hp.restrict hc h₁.1 h₂.1 hw) (by
    rw [History.displacement,hs,hf,Int.cast_sub]
    exact hfar)
  have hsum := score_three A v hc hp.1 h₁.1 h₂.1 hw
  linarith only [hL,hx,hleft,hright,hmid,hsum]

lemma distance (hc : Cutting X) (hL : 0 < L)
    (hu : ∀ q, Segment u b y (3*W) X q → score A v q ≤ L)
    (hd : ∀ q, Segment u b y (3*W) X q →
      W ≤ |(q.displacement:ℝ)| → score A v q ≤ -4*L)
    (hp : Segment u b y (3*W) X p) (hx : 0 < score A v p)
    (h₁ : p.On none c) (h₂ : p.On none d) : |(p.site d:ℝ)-p.site c| < W := by
  rcases le_total c d with h|h
  · exact ordered_distance hc hL hu hd hp hx h₁ h₂ h
  rw [abs_sub_comm]
  exact ordered_distance hc hL hu hd hp hx h₂ h₁ h

lemma cover_success {v u b y W x L : ℝ} {X : AxisZ} (hc : Cutting X)
    (hW : 4 ≤ W) (hL : 0 < L) (hx : 0 < x)
    (hu : ∀ p, Segment u b y (3*W) X p → score A v p ≤ L)
    (hd : ∀ p, Segment u b y (3*W) X p →
      W ≤ |(p.displacement:ℝ)| → score A v p ≤ -4*L) :
    ∀ p, High A v u (u+b) (3*W) x y X p →
      ∃ i ∈ Common.shifts W, High A v u (u+b) W x (y+i) X p := by
  rintro p ⟨hp,ha,hb,hJ,hs⟩
  have hseg : Segment u b y (3*W) X p := ⟨hp,ha,hb,hJ⟩
  obtain ⟨c,hc',hmin⟩ := Common.Path.leftmost hp
  have hw : |(p.site c:ℝ)-y| ≤ 3*W := hJ c hc'
  obtain ⟨i,hi,hl,hr⟩ := Common.Path.centre hW hw
  refine ⟨i,hi,hp,ha,hb,?_,hs⟩
  intro d hd'
  have h₁ : (p.site c:ℝ) ≤ p.site d := Int.cast_le.mpr (hmin d hd')
  have h₂ := (abs_lt.mp (distance hc hL hu hd hseg (hx.trans_le hs) hc' hd')).2
  change |(p.site d:ℝ)-(y+i)| ≤ W
  exact abs_le.mpr ⟨by linarith only [h₁,hr],by linarith only [h₂,hl]⟩

end TetrominoDeposition.Sh.A3
