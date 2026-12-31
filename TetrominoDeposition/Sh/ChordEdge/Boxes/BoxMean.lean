/-
Le Chen. P:sh-chord B1. The capped mean contradiction at fixed r and T, then uniformity. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Parameters
public import TetrominoDeposition.Sh.ChordEdge.Boxes.Follow
public import TetrominoDeposition.Sh.ChordEdge.Boxes.ListBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

open Link.MarkReplace
open Edge (row rev maxSum listOf signedBall listConst)

variable {μ : Measure Mark} {Q : Measure Film} [IsProbabilityMeasure Q]
  {f : Film} {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time} {x y z q : ℤ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Counts} {B : Ω → Marks} {g : Ω → Film}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

variable {ξ : ℝ}

omit [IsProbabilityMeasure μ] in
lemma model_full (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) :
    AtLeast P 1 fun ω => readyFilm (g ω) ∧ frames (g ω) = N ω ∧ labels (g ω) = B ω := by
  refine AtLeast.of_outer (S:=∅) (by simp) ?_
  exact (on_model hc hg he).mono fun _ hw _ => hw

omit [IsProbabilityMeasure μ] in
lemma box_mean_at (hc : Inputs μ Q frames labels) (hg : MeasurePreserving g P Q)
    (he : ∀ᵐ ω ∂P, tape (g ω) = (N ω,B ω)) (hs : Sizes μ P N B v)
    (hr : 1 ≤ r) (hT : r ≤ T) (hρ : 0 < ρ) (hw : 4 ≤ ρ*r)
    (hσ : 0 < σ) (z : ℤ) (hξ : 0 < ξ) (a : Settings D C ρ σ b ξ)
    (hi : Integrable (box μ N B v (scale μ P N B v T r) r ρ σ b z) P)
    (hp : ∀ᶠ k : ℕ in atTop, AtLeast P (3/4) fun ω => ∃ x q,
      Chain (N ω) (B ω) (chordTime μ r) k x q ∧ travel r k x ≤ D*k ∧
        fast r v (scale μ P N B v T r) a.L C (ξ/16) k x q) :
    -ξ ≤ ∫ ω, box μ N B v (scale μ P N B v T r) r ρ σ b z ω ∂P := by
  by_contra! hbad
  let t := chordTime μ r
  let M := scale μ P N B v T r
  let W := capped t ⌊ρ*r⌋₊ v M r σ b a.H (leftEnd r ρ)
  have hm (i j) : Measurable (W i j) :=
    (Edge.clipB_meas a.H).comp (read_meas _ _ _ _ _)
  have hb (i j f) : |W i j f| ≤ a.H := Edge.abs_clipB a.H_pos.le _
  have hd := deviation hc hg hm hb a.H_pos hξ
    (capped_mean hc hg he a.H_pos a.H_ge hi hbad.le (leftEnd r ρ))
    a.rate a.rate_pos a.rate_le a.gamma_pos a.few
  obtain ⟨k,hk,hp',hd'⟩ := ((eventually_ge_atTop 1).and (hp.and hd)).exists
  have htail := gain_excess hc hg he hs hr hT D hk a.H_pos
  have hu := (hp'.both htail (c:=1/2) (by norm_num)).both hd' (c:=1/4) (by norm_num)
  obtain ⟨ω,⟨⟨⟨x,q,hx,ht,hf⟩,htail'⟩,hu'⟩,hω,hn,hB⟩ :=
    (hu.both (model_full hc hg he) (c:=1/4) (by norm_num)).some (by norm_num)
  have he' := (htail' x q hx ht).trans
    (mul_le_mul_of_nonneg_right a.H_high (Nat.cast_nonneg k))
  rw [← hn,← hB] at hx
  have hM : 0 < M := zero_lt_one.trans_le (scale_one hr)
  obtain ⟨s,hmem,hlarge⟩ := follow hω hr hρ hw hM hσ a.H_pos a.gamma_pos
    (zero_lt_one.trans a.tilt) a.track hξ a.slow b hx hf he'
  exact (hu' s hmem).not_ge hlarge

omit [IsProbabilityMeasure μ] in
theorem fast_boxes (h : Inputs μ P N B) (hs : Sizes μ P N B (chordSpeed μ P N B 0))
    (hl : ListBounds μ P N B (chordSpeed μ P N B 0) D C)
    (ht : TiltTest μ P N B (chordSpeed μ P N B)) (hp : IsChordSlope (chordSpeed μ P N B) 1) :
    FastBoxes μ P N B (chordSpeed μ P N B 0) := by
  intro ρ σ b hρ hρ' hσ _ hb
  obtain ⟨Q,hQ,hc,g,hg,he⟩ := build_model h
  have hb' := zero_lt_one.trans_le hb
  have hrho : ρ ≤ 1 := by linarith
  constructor
  · exact fun _ _ hr hT => box_stats hc hg he hs hr hT hrho hb'.le σ
  intro ε hε
  let ξ := min ε 1
  have hξ : 0 < ξ := lt_min hε zero_lt_one
  have hξ' : ξ ≤ 1 := min_le_right _ _
  obtain ⟨a⟩ := settings D C b σ hρ hξ
  have hf := fast_travel hl ht hp a.tilt (by positivity : 0 < ξ/16) (by linarith)
  filter_upwards [hf,eventually_ge_atTop 1,eventually_ge_atTop (4/ρ)] with r hfast hr hr'
  intro T hT z
  obtain ⟨_,hi,hm,hu⟩ := box_stats hc hg he hs hr hT hrho hb'.le σ z
  have hw : 4 ≤ ρ*r := by rw [mul_comm]; exact (div_le_iff₀ hρ).mp hr'
  have hlo := box_mean_at hc hg he hs hr hT hρ hw hσ z hξ a hi (hfast T hT)
  have hmean := (neg_le_neg (show ξ ≤ ε from min_le_left _ _)).trans hlo
  exact ⟨hmean,cutoff_risk hb' hi hm hu hmean⟩

end TetrominoDeposition.Sh.ChordEdge.Boxes
